import Proof.Recursive.Spec

/-! Elementary binary arithmetic for the exchange. Toggling bit d preserves
the lower d bits and the quotient above d. Reversal turns those low bits
into the prefix of the interval in the exchange buffer. -/

namespace RecursiveSpec

variable {d k r b i : Nat} {p : Profile} {e : Edge}

/-- A successful profile check determines the rank power and exact block size. -/
theorem fits_iff (p : Profile) :
    p.fits = true ↔ 0 < p.ranks ∧ p.ranks < 2^32 ∧ p.ranks = 2^p.depth ∧
      0 < p.total ∧ p.total < 2^64 ∧ p.ranks ∣ p.total ∧ p.count < 2^32 := by
  simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem ranks_eq (h : p.fits = true) : p.ranks = 2^p.depth :=
  ((fits_iff p).mp h).2.2.1

theorem block_bytes (h : p.fits = true) :
    0 < p.total / p.ranks ∧ p.ranks * (p.total / p.ranks) = p.total := by
  obtain ⟨_,_,_,ht,_,divides,_⟩ := (fits_iff p).mp h
  have exactSize := Nat.mul_div_cancel' divides
  refine ⟨?_,exactSize⟩
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz, Nat.mul_zero] at exactSize
  omega

/-! ## Pairing -/

theorem bit_lt (d r : Nat) : bit d r < 2 := Nat.mod_lt _ (by decide)

private theorem flip (x : Nat) :
    (x ^^^ 1) = if x % 2 = 0 then x+1 else x-1 := by
  have high : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have low := Nat.xor_mod_two_eq_one (a := x) (b := 1)
  simp only [Nat.mod_eq_of_lt (by decide : 1 < 2), iff_true] at low
  split <;> omega

theorem peer_xor (d r : Nat) : peer d r = r ^^^ 2^d := by
  have suffix : (r ^^^ 2^d) % 2^d = r % 2^d := by rw [Nat.xor_mod_two_pow]; simp
  have original := Nat.mod_add_div r (2^d)
  rw [← Nat.mod_add_div (r ^^^ 2^d) (2^d), suffix, Nat.xor_div_two_pow,
    Nat.div_self (Nat.two_pow_pos d), flip, peer, bit]
  split
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · next h =>
    have nz : r / 2^d ≠ 0 := fun eq => h (by rw [eq])
    have := Nat.mul_le_mul_left (2^d) (Nat.one_le_iff_ne_zero.mpr nz)
    rw [Nat.mul_sub, Nat.mul_one]
    omega

theorem peer_lt (hd : d < k) (hr : r < 2^k) : peer d r < 2^k := by
  rw [peer_xor]
  exact Nat.xor_lt_two_pow hr (Nat.pow_lt_pow_right (by decide) hd)

theorem peer_involutive (d r : Nat) : peer d (peer d r) = r := by
  rw [peer_xor, peer_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem peer_mod (d r : Nat) : peer d r % 2^d = r % 2^d := by
  rw [peer_xor, Nat.xor_mod_two_pow]; simp

theorem peer_div (d r : Nat) : peer d r / 2^(d+1) = r / 2^(d+1) := by
  rw [peer_xor, Nat.xor_div_two_pow, Nat.div_eq_of_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d)), Nat.xor_zero]

theorem bit_peer (d r : Nat) : bit d (peer d r) = 1 - bit d r := by
  rw [bit, peer_xor, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos d), flip, bit]
  split <;> omega

theorem peer_ne (d r : Nat) : peer d r ≠ r := by
  intro eq
  have h := bit_peer d r
  rw [eq] at h
  omega

/-! ## Bit-reversed block positions -/

theorem rev_lt (d r : Nat) : rev d r < 2^d := by
  induction d with
  | zero => simp [rev]
  | succ d ih =>
    have := bit_lt d r
    rw [rev, Nat.pow_succ]
    omega

theorem rev_div_two (d r : Nat) : rev (d+1) r / 2 = rev d r := by
  have := bit_lt d r
  rw [rev]
  omega

theorem rev_mod_two (d r : Nat) : rev (d+1) r % 2 = bit d r := by
  have := bit_lt d r
  rw [rev]
  omega

theorem rev_prefix (hd : d ≤ k) (r : Nat) : rev k r / 2^(k-d) = rev d r := by
  induction hd with
  | refl => simp
  | step h ih =>
    rw [Nat.succ_sub h, Nat.pow_succ', ← Nat.div_div_eq_div_mul, rev_div_two, ih]

theorem rev_div (hd : d < k) (r : Nat) : rev k r / 2^(k-(d+1)) = rev (d+1) r :=
  rev_prefix hd r

private theorem rev_low (d r : Nat) :
    rev (d+1) r = 2^d * (r % 2) + rev d (r / 2) := by
  induction d with
  | zero => simp [rev, bit]
  | succ d ih =>
    rw [rev, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ', rev.eq_2 (r/2) d,
      bit, bit, Nat.div_div_eq_div_mul, Nat.pow_succ']
    omega

/-- The next slot depends only on the already populated half-index slot. -/
theorem rev_successor (k r : Nat) :
    rev (k+1) r = rev (k+1) (r/2) / 2 + (r%2) * 2^k := by
  rw [rev_low, rev_div_two, Nat.mul_comm, Nat.add_comm]

theorem rev_twice (d r : Nat) : rev d (rev d r) = r % 2^d := by
  induction d with
  | zero => simp [rev, Nat.mod_one]
  | succ d ih =>
    rw [rev_low, rev_mod_two, rev_div_two, ih, Nat.pow_succ, Nat.mod_mul, bit, Nat.add_comm]

theorem rev_involutive (hr : r < 2^k) : rev k (rev k r) = r := by
  rw [rev_twice, Nat.mod_eq_of_lt hr]

theorem rev_eq_iff (d r b : Nat) : rev d b = rev d r ↔ owns d r b := by
  constructor
  · intro eq
    exact (rev_twice d b).symm.trans ((congrArg (rev d) eq).trans (rev_twice d r))
  · intro own
    have h : rev d (rev d (rev d b)) = rev d (rev d (rev d r)) := by
      rw [rev_twice d b, rev_twice d r, show b % 2^d = r % 2^d from own]
    rwa [rev_involutive (rev_lt d b), rev_involutive (rev_lt d r)] at h

theorem rev_peer (d r : Nat) : rev (d+1) (peer d r) = rev (d+1) r ^^^ 1 := by
  have same := (rev_eq_iff d r (peer d r)).mpr (peer_mod d r)
  have := bit_lt d r
  rw [flip, rev_mod_two, rev, rev, same, bit_peer]
  split <;> omega

theorem rev_injective {x y : Nat} (hx : x < 2^k) (hy : y < 2^k)
    (eq : rev k x = rev k y) : x = y :=
  (rev_involutive hx).symm.trans ((congrArg (rev k) eq).trans (rev_involutive hy))

private theorem perm_of_inverse (n : Nat) (f : Nat → Nat) (bound : ∀ r < n, f r < n)
    (inv : ∀ r < n, f (f r) = r) : ((List.range n).map f).Perm (List.range n) := by
  have nd : ((List.range n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro x y hx hy lt eq
    have same := congrArg f eq
    rw [inv x (List.mem_range.mp hx), inv y (List.mem_range.mp hy)] at same
    exact Nat.ne_of_lt lt same
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr ?_
  intro r
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ bound i hi, fun hr => ⟨f r, bound _ hr, inv _ hr⟩⟩

theorem rev_perm (k : Nat) :
    ((List.range (2^k)).map (rev k)).Perm (List.range (2^k)) :=
  perm_of_inverse _ _ (fun r _ => rev_lt k r) (fun _ hr => rev_involutive hr)

theorem peer_perm (hd : d < k) :
    ((List.range (2^k)).map (peer d)).Perm (List.range (2^k)) :=
  perm_of_inverse _ _ (fun _ hr => peer_lt hd hr) (fun r _ => peer_involutive d r)

/-! ## Intervals and normalized wire sizes -/

theorem span_pos (k d : Nat) : 0 < span k d := Nat.two_pow_pos _

theorem span_mul (hd : d < k) : 2^(d+1) * span k d = 2^k := by
  rw [span, ← Nat.pow_add, Nat.add_sub_of_le hd]

theorem start_add_span_le (hd : d < k) (g : Bool) (r : Nat) :
    start k d g r + span k d ≤ 2^k := by
  rw [start, ← Nat.succ_mul, ← span_mul hd]
  exact Nat.mul_le_mul_right _ (rev_lt _ _)

theorem width_eq (h : p.fits = true) (hd : d < p.depth) :
    span p.depth d * (p.total / p.ranks) = p.total / (2 * 2^d) := by
  have eq : 2^(d+1) * (span p.depth d * (p.total / p.ranks)) = p.total := by
    rw [← Nat.mul_assoc, span_mul hd, ← ranks_eq h, (block_bytes h).2]
  rw [← Nat.pow_succ']
  exact (Nat.mul_div_cancel_left _ (Nat.two_pow_pos (d+1))).symm.trans
    (congrArg (· / 2^(d+1)) eq)

theorem owns_iff_slot (hd : d ≤ k) (r b : Nat) :
    owns d r b ↔ rev d r * 2^(k-d) ≤ rev k b ∧
      rev k b < rev d r * 2^(k-d) + 2^(k-d) := by
  rw [← rev_eq_iff, ← rev_prefix hd b, Nat.div_eq_iff (Nat.two_pow_pos _)]
  have := Nat.two_pow_pos (k-d)
  omega

theorem start_iff (hd : d < k) (g : Bool) (r b : Nat) :
    start k d g r ≤ rev k b ∧ rev k b < start k d g r + span k d ↔
    owns (d+1) (if g then r else peer d r) b := (owns_iff_slot hd _ _).symm

/-- Compute an offset from a physical slot using its upper bits. Only
the scatter sender flips the last bit of this prefix. -/
theorem start_slot (hd : d < k) (g : Bool) (r : Nat) :
    let top := rev k r / span k d
    start k d g r = (if g then top else top ^^^ 1) * span k d := by
  have front : rev k r / span k d = rev (d+1) r := rev_div hd _
  cases g <;> simp [start, front, rev_peer]

/-! ## Edge domain and matching sender -/

theorem mem_edges : e ∈ edges p ↔
    e.gather ∈ p.op.phases ∧ e.rank < p.ranks ∧ 1 ≤ e.step ∧ e.step ≤ p.depth := by
  cases e with
  | mk g r j =>
    simp only [edges, List.mem_flatMap, List.mem_range, List.mem_map, Edge.mk.injEq]
    constructor
    · rintro ⟨_,hg,_,hr,t,ht,rfl,rfl,rfl⟩
      exact ⟨hg,hr,by omega,by omega⟩
    · rintro ⟨hg,hr,hj,hk⟩
      exact ⟨g,hg,r,hr,j-1,by omega,rfl,rfl,by omega⟩

theorem depth_lt (he : e ∈ edges p) : e.depth p < p.depth := by
  obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he
  unfold Edge.depth
  split <;> omega

theorem chunk_bytes_eq_total_div (he : e ∈ edges p) (h : p.fits = true) :
    (e.chunk p).2 = p.total / 2^(e.depth p+1) := by
  rw [Nat.pow_succ']
  exact width_eq h (depth_lt he)

theorem target_lt (h : p.fits = true) (he : e ∈ edges p) : e.target p < p.ranks := by
  have hr := (mem_edges.mp he).2.1
  rw [ranks_eq h] at hr ⊢
  exact peer_lt (depth_lt he) hr

theorem target_ne (p : Profile) (e : Edge) : e.target p ≠ e.rank := peer_ne _ _

theorem opposite_mem (h : p.fits = true) (he : e ∈ edges p) : e.opposite p ∈ edges p := by
  obtain ⟨phase,_,steps⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨phase,target_lt h he,steps⟩

theorem opposite_target (p : Profile) (e : Edge) : (e.opposite p).target p = e.rank :=
  peer_involutive _ _

theorem opposite_involutive (p : Profile) (e : Edge) :
    (e.opposite p).opposite p = e := by
  rw [Edge.opposite, opposite_target]
  rfl

/-- The actual stage chunk has positive length and fits the byte vector. -/
theorem chunk_bounds (h : p.fits = true) (he : e ∈ edges p) :
    0 < (e.chunk p).2 ∧ (e.chunk p).1 + (e.chunk p).2 ≤ p.total := by
  obtain ⟨pos, total⟩ := block_bytes h
  have within := start_add_span_le (depth_lt he) e.gather e.rank
  rw [← ranks_eq h] at within
  simp only [Edge.chunk, ← Nat.add_mul]
  exact ⟨Nat.mul_pos (span_pos ..) pos, Nat.le_trans (Nat.mul_le_mul_right _ within) (Nat.le_of_eq total)⟩

theorem blocks_length (p : Profile) (e : Edge) :
    (e.blocks p).length = span p.depth (e.depth p) := by simp [Edge.blocks]

theorem blocks_nodup (he : e ∈ edges p) : (e.blocks p).Nodup := by
  let s := start p.depth (e.depth p) e.gather e.rank
  have bound : s + span p.depth (e.depth p) ≤ 2^p.depth :=
    start_add_span_le (depth_lt he) _ _
  rw [Edge.blocks, List.Nodup, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj lt eq
  change rev p.depth (s+i) = rev p.depth (s+j) at eq
  have := List.mem_range.mp hj
  exact Nat.ne_of_lt (Nat.add_lt_add_left lt s) (rev_injective (by omega) (by omega) eq)

/-- Wire slots enumerate all and only the selected blocks, without padding. -/
theorem mem_blocks_slot (h : p.fits = true) (he : e ∈ edges p) :
    b ∈ e.blocks p ↔ b < p.ranks ∧
      start p.depth (e.depth p) e.gather e.rank ≤ rev p.depth b ∧
      rev p.depth b < start p.depth (e.depth p) e.gather e.rank + span p.depth (e.depth p) := by
  let s := start p.depth (e.depth p) e.gather e.rank
  have bound : s + span p.depth (e.depth p) ≤ 2^p.depth :=
    start_add_span_le (depth_lt he) _ _
  rw [ranks_eq h]
  simp only [Edge.blocks, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have lt : s+j < 2^p.depth := by omega
    refine ⟨rev_lt _ _, ?_⟩
    rw [rev_involutive lt]
    omega
  · rintro ⟨hb,lo,hi⟩
    exact ⟨rev p.depth b - s, by omega, by rw [Nat.add_sub_of_le lo, rev_involutive hb]⟩

theorem mem_blocks (h : p.fits = true) (he : e ∈ edges p) :
    b ∈ e.blocks p ↔ b < p.ranks ∧
      owns (e.depth p + 1) (if e.gather then e.rank else e.target p) b := by
  rw [mem_blocks_slot h he, start_iff (depth_lt he)]
  rfl

theorem mem_blocks_bytes (h : p.fits = true) (he : e ∈ edges p) :
    let off := rev p.depth b * (p.total / p.ranks)
    b ∈ e.blocks p ↔ b < p.ranks ∧ (e.chunk p).1 ≤ off ∧
      off + p.total / p.ranks ≤ (e.chunk p).1 + (e.chunk p).2 := by
  have pos := (block_bytes h).1
  rw [mem_blocks_slot h he]
  dsimp only [Edge.chunk]
  rw [← Nat.succ_mul, ← Nat.add_mul]
  exact and_congr_right fun _ => and_congr
    ⟨Nat.mul_le_mul_right _, fun h => Nat.le_of_mul_le_mul_right h pos⟩
    ⟨Nat.mul_le_mul_right _, fun h => Nat.le_of_mul_le_mul_right h pos⟩

/-! ## Stable declaration order -/

theorem edges_length (p : Profile) : (edges p).length = p.count := by
  simp only [edges, Profile.count, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate_nat, Nat.mul_assoc]

def Earlier (e f : Edge) : Prop :=
  (e.gather = false ∧ f.gather = true) ∨ e.gather = f.gather ∧
    (e.rank < f.rank ∨ e.rank = f.rank ∧ e.step < f.step)

theorem edges_sorted (p : Profile) : (edges p).Pairwise Earlier := by
  have phases : p.op.phases.Pairwise fun x y => x = false ∧ y = true := by
    cases p.op <;> simp [Op.phases]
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

private theorem flat_index {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {xs : List α} (rows : α → List β) (size : Nat) (fixed : ∀ x, (rows x).length = size)
    (unique : (xs.flatMap rows).Nodup) {x : α} (hx : x ∈ xs) {y : β} (hy : y ∈ rows x) :
    (xs.flatMap rows).idxOf y = xs.idxOf x * size + (rows x).idxOf y := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    rw [List.flatMap_cons, List.idxOf_append, List.idxOf_cons]
    by_cases eq : a = x
    · subst a; simp [hy]
    · obtain ⟨_,tail,disjoint⟩ := List.nodup_append.mp unique
      have inTail := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      have here : y ∈ as.flatMap rows := List.mem_flatMap.mpr ⟨_,inTail,hy⟩
      have absent : y ∉ rows a := fun h => disjoint y h y here rfl
      rw [ite_eq_right (mt beq_iff_eq.mp eq), ite_eq_right absent, ih tail inTail, fixed, Nat.succ_mul]
      omega

/-- Each edge has a fixed offset within its group, also when the gather
runs alone. The first offset of the second phase is ranks times depth. -/
theorem edge_index (he : e ∈ edges p) :
    (edges p).idxOf e =
      ((if e.gather && p.op == .allReduce then p.ranks else 0) + e.rank) * p.depth +
        (e.step-1) := by
  let row := fun g r => (List.range p.depth).map fun j => Edge.mk g r (j+1)
  let phase := fun g => (List.range p.ranks).flatMap (row g)
  obtain ⟨hg,hr,lo,hi⟩ := mem_edges.mp he
  have rankSize (g r) : (row g r).length = p.depth := by simp [row]
  have phaseSize (g) : (phase g).length = p.ranks * p.depth := by
    simp only [phase, List.length_flatMap, rankSize, List.map_const', List.sum_replicate_nat,
      List.length_range]
  have atStep : e.step-1 < (row e.gather e.rank).length := by rw [rankSize]; omega
  have same : (row e.gather e.rank)[e.step-1] = e := by
    simp [row, List.getElem_range, Nat.sub_add_cancel lo]
  have mem := List.getElem_mem atStep
  rw [same] at mem
  have inPhase : e ∈ phase e.gather :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hr,mem⟩
  have noDup := edges_nodup p
  have phaseND : (phase e.gather).Nodup := (List.pairwise_flatMap.mp noDup).1 _ hg
  have rowND : (row e.gather e.rank).Nodup :=
    (List.pairwise_flatMap.mp phaseND).1 _ (List.mem_range.mpr hr)
  have stepIndex := rowND.idxOf_getElem _ atStep
  rw [same] at stepIndex
  have rankIndex := (List.nodup_range (n := p.ranks)).idxOf_getElem e.rank (by simpa using hr)
  rw [List.getElem_range] at rankIndex
  have phaseIndex : p.op.phases.idxOf e.gather =
      if e.gather && p.op == .allReduce then 1 else 0 := by
    cases op : p.op <;> cases g : e.gather <;> simp [op, g, Op.phases] at hg ⊢
    rfl
  change (p.op.phases.flatMap phase).idxOf e = _
  rw [flat_index phase _ phaseSize noDup hg inPhase, flat_index (row e.gather) _
    (rankSize _) phaseND (List.mem_range.mpr hr) mem, stepIndex, rankIndex, phaseIndex]
  split <;> simp [Nat.add_mul, Nat.add_assoc]

end RecursiveSpec
