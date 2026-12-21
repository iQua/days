import Proof.Recursive.Laws

/-! The round number orders the two signals needed at each exchange.
It is a proof measure, independent of the compiler's rank-major ID order.
Each phase sends the same geometric series of block counts in opposite orders. -/

namespace RecursiveSpec

variable {p : Profile} {e f a b : Edge} {r : Nat}

/-- Count both phases of a combined operation on one scale, starting at one. -/
def Edge.round (e : Edge) (p : Profile) :=
  (if e.gather && p.op == .allReduce then p.depth else 0) + e.step

def rounds (p : Profile) := p.op.phases.length * p.depth

theorem round_bounds (he : e ∈ edges p) :
    1 ≤ e.round p ∧ e.round p ≤ rounds p := by
  obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he
  cases op : p.op <;> cases g : e.gather <;>
    simp [Edge.round, rounds, op, g, Op.phases] <;> omega

theorem round_injective (he : e ∈ edges p) (hf : f ∈ edges p)
    (rank : e.rank = f.rank) (same : e.round p = f.round p) : e = f := by
  obtain ⟨eg,_,el,eu⟩ := mem_edges.mp he
  obtain ⟨fg,_,fl,fu⟩ := mem_edges.mp hf
  suffices e.gather = f.gather ∧ e.step = f.step by
    cases e; cases f; simp_all
  cases op : p.op <;> cases x : e.gather <;> cases y : f.gather <;>
    simp [Edge.round, op, x, y, Op.phases] at eg fg same ⊢ <;> omega

theorem previous_none (he : e ∈ edges p) :
    e.previous p = none ↔ e.round p = 1 := by
  obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he
  unfold Edge.previous Edge.round
  split <;> split <;> simp <;> omega

/-- At the phase transition the last scatter is the local predecessor.
There is no transition in either standalone operation. -/
theorem previous_mem (he : e ∈ edges p) (prev : e.previous p = some a) :
    a ∈ edges p ∧ a.rank = e.rank ∧ a.round p + 1 = e.round p := by
  obtain ⟨phase,rank,lo,hi⟩ := mem_edges.mp he
  unfold Edge.previous at prev
  split at prev
  · cases prev
    simp only [mem_edges, Edge.round, phase, rank, true_and]
    omega
  · split at prev
    · rename_i which
      obtain ⟨g,op⟩ := Bool.and_eq_true_iff.mp which
      cases prev
      simp [mem_edges, Edge.round, beq_iff_eq.mp op, Op.phases, g, rank]
      omega
    · contradiction

theorem waits_none (he : e ∈ edges p) : e.waits p = none ↔ e.round p = 1 := by
  rw [Edge.waits, Option.map_eq_none_iff, previous_none he]

theorem waits_decrease (h : p.fits = true) (he : e ∈ edges p)
    (hw : e.waits p = some (a,b)) :
    a ∈ edges p ∧ b ∈ edges p ∧ a.rank = e.rank ∧ b.target p = e.rank ∧
    a.round p + 1 = e.round p ∧ b.round p + 1 = e.round p := by
  obtain ⟨prev,hp,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨mem,rank,step⟩ := previous_mem he hp
  exact ⟨mem, opposite_mem h mem, rank, (opposite_target p prev).trans rank, step, step⟩

/-- The rank and the preceding round select a unique local completion
and a unique incoming delivery. Both are needed even at the phase boundary. -/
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
    have localEq : prev = a := round_injective mem ha (rank.trans ar.symm) (by omega)
    have rev : prev = b.opposite p :=
      round_injective mem (opposite_mem h hb) (rank.trans br.symm)
        (show prev.round p = b.round p by omega)
    rw [Edge.waits, hp, Option.map_some, rev, opposite_involutive, ← rev, localEq]

/-- Transitive dependence along either kind of wait. -/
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

/-- An internal dependency fits on its own. Only an entry wait can overflow. -/
theorem join_eq (h : p.fits = true) (he : e ∈ edges p) (entry : Nat) :
    e.join p entry = if e.round p = 1 ∧ 2^64 ≤ entry then none
      else some (((e.waits p).map fun x => (x.2.chunk p).2).getD entry) := by
  unfold Edge.join
  cases hw : e.waits p with
  | none =>
    have first := (waits_none he).mp hw
    by_cases lt : entry < 2^64 <;> simp [first, lt, Nat.not_le]
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have nonfirst : e.round p ≠ 1 := fun first => by
      rw [(waits_none he).mpr first] at hw; contradiction
    have bound := (chunk_bounds h (waits_decrease h he hw).2.1).2
    have total := ((fits_iff _).mp h).2.2.2.2.1
    have small : (b.chunk p).2 < 2^64 := by omega
    simp [small,nonfirst]

/-- At a singleton there are no sends or completion events. -/
theorem singleton (h : p.ranks = 1) :
    p.depth = 0 ∧ edges p = [] ∧ last p 0 = none := by
  have d : p.depth = 0 := by rw [Profile.depth, h]; rfl
  simp [d, last, List.eq_nil_iff_length_eq_zero, edges_length, Profile.count]

theorem last_pair (h : p.fits = true) (hr : r < p.ranks) (positive : 0 < p.depth) :
    ∃ a b, last p r = some (a,b) ∧ a ∈ edges p ∧ b ∈ edges p ∧
      a.rank = r ∧ b.target p = r ∧ a.round p = rounds p ∧ b.round p = rounds p := by
  let e : Edge := ⟨p.op != .reduceScatter, r, p.depth⟩
  have mem : e ∈ edges p := by
    refine mem_edges.mpr ⟨?_,hr,positive,Nat.le_refl _⟩
    cases op : p.op <;> simp [e,op,Op.phases]
  have final : e.round p = rounds p := by
    cases op : p.op <;> simp [e, Edge.round, rounds, op, Op.phases] <;> omega
  exact ⟨e, e.opposite p, by rw [last, ite_eq_right (Nat.ne_of_gt positive)],
    mem, opposite_mem h mem, rfl, opposite_target p e, final, final⟩

/-! ## Exact message and byte counts -/

private theorem doubling (k : Nat) :
    ((List.range k).map fun i => 2^i).sum = 2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.pow_succ]
    simp only [List.map_singleton, List.sum_singleton]
    have := Nat.two_pow_pos k
    omega

private theorem halving (k : Nat) :
    ((List.range k).map fun i => span k i).sum = 2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have tail : (fun i => span (k+1) i) ∘ Nat.succ = span k := by
      funext i; simp [span]
    rw [tail, ih, Nat.pow_succ]
    have := Nat.two_pow_pos k
    simp only [span, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    omega

private theorem scale_sum (xs : List Nat) (f : Nat → Nat) (b : Nat) :
    (xs.map fun j => f j * b).sum = (xs.map f).sum * b := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_mul]

private theorem sum_flat {α : Type} (xs : List α) (f : α → List Edge) (size : Edge → Nat) :
    ((xs.flatMap f).map size).sum = (xs.map fun x => ((f x).map size).sum).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- One phase sends exactly n-1 blocks at each rank. The final step of
scatter and the initial step of gather each send one block. -/
theorem rank_bytes (h : p.fits = true) (g : Bool) (r : Nat) :
    ((List.range p.depth).map fun j => ((Edge.mk g r (j+1)).chunk p).2).sum =
      (p.ranks - 1) * (p.total / p.ranks) := by
  dsimp only [Edge.chunk, Edge.depth]
  rw [scale_sum]
  congr 1
  rw [ranks_eq h]
  cases g with
  | false => simpa [Nat.add_sub_cancel] using halving p.depth
  | true =>
    rw [← doubling p.depth]
    congr 1
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp [span, show p.depth - (p.depth - (i + 1) + 1) = i by omega]

/-- Filtering the emitted vector for a rank and phase gives its exact
one-based step sequence. -/
theorem rank_steps {g : Bool} (hg : g ∈ p.op.phases) (hr : r < p.ranks) :
    ((edges p).filter fun e => e.gather == g && e.rank == r) =
      (List.range p.depth).map fun j => Edge.mk g r (j+1) := by
  have left := (edges_sorted p).filter (fun e => e.gather == g && e.rank == r)
  have right : ((List.range p.depth).map fun j => Edge.mk g r (j+1)).Pairwise Earlier :=
    List.pairwise_lt_range.map _ fun _ _ lt => .inr ⟨rfl,.inr ⟨rfl,Nat.succ_lt_succ lt⟩⟩
  have ne : ∀ {x y}, Earlier x y → x ≠ y := by
    rintro x y ex rfl
    simp [Earlier] at ex
  refine List.Perm.eq_of_pairwise ?_ left right
    ((List.perm_ext_iff_of_nodup (left.imp ne) (right.imp ne)).mpr ?_)
  · intro x y hx hy xy yx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,hs⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    simp [Earlier,hs.1,hs.2] at xy yx
    omega
  · rintro ⟨phase,rank,step⟩
    simp only [List.mem_filter, mem_edges, Bool.and_eq_true, beq_iff_eq,
      List.mem_map, List.mem_range, Edge.mk.injEq]
    constructor
    · rintro ⟨⟨_,_,lo,hi⟩,rfl,rfl⟩
      exact ⟨step-1,by omega,rfl,rfl,by omega⟩
    · rintro ⟨i,hi,rfl,rfl,rfl⟩
      exact ⟨⟨hg,hr,by omega,by omega⟩,rfl,rfl⟩

theorem traffic_bytes (h : p.fits = true) :
    ((edges p).map fun e => (e.chunk p).2).sum =
      p.op.phases.length * (p.ranks - 1) * p.total := by
  simp only [edges, sum_flat, List.map_map, Function.comp_def, rank_bytes h,
    List.map_const', List.sum_replicate_nat, List.length_range]
  rw [Nat.mul_left_comm p.ranks, (block_bytes h).2, Nat.mul_assoc]

theorem schedule_cost (h : p.fits = true) :
    let passes := if p.op == .allReduce then 2 else 1
    (edges p).length = passes * p.ranks * p.depth ∧
    ((edges p).map fun e => (e.chunk p).2).sum = passes * (p.ranks - 1) * p.total := by
  rw [edges_length, traffic_bytes h]
  cases op : p.op <;> simp [Profile.count, op, Op.phases]

end RecursiveSpec
