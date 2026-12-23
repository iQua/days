import Proof.Collective.Ring

/-! # What the ranks of a ring hold when it is done

`Proof.Collective.Spec` says which messages a ring sends. This file says what they carry. The
content of a rank is symbolic: for every byte of the declared total, which ranks' inputs the value
there has been reduced from. One step runs the stages of `ringStage` with the same step number.
Each rank sends what it held after the preceding step.

* In a **reduce-scatter** step a rank hands its partial result for a block on and keeps no part of
  it, and it adds what it receives to its own input (Patarasuk and Yuan 2009, §4; Thakur et al.
  2005, §4.5).
* In an **AllGather** step a rank keeps what it sends and stores what it receives
  (Thakur et al. 2005, §4.1).

The results are for each channel and each byte of the channel's slices. They hold for both rules
that divide the total into blocks. `equal_covers` and `uniform_covers` say which bytes the slices
contain, and `never_sent` says what the ranks hold for the others. -/

namespace CollectiveSpec

/-- For each rank and byte, the ranks whose inputs the value there contains. -/
abbrev Contents := Nat → Nat → Nat → Prop

/-- Whether a stage carries byte `x`. -/
def Stage.carries (s : Stage) (x : Nat) : Prop := s.offset ≤ x ∧ x < s.offset + s.bytes

/-- Whether byte `x` is in the slice of block `b` that channel `k` carries. -/
def within (C : Collective) (k b x : Nat) : Prop :=
  (slice C k b).1 ≤ x ∧ x < (slice C k b).1 + (slice C k b).2

/-- What rank `r` receives in step `s` when the ranks hold `H`. -/
def received (C : Collective) (i k s : Nat) (H : Contents) : Contents := fun r x j =>
  ∃ q < C.n, (ringStage C i k q s).target = r ∧ (ringStage C i k q s).carries x ∧ H q x j

/-- What rank `r` keeps of its own content in step `s`. -/
def kept (C : Collective) (i k s : Nat) (H : Contents) : Contents := fun r x j =>
  (C.algorithm.phases.getD i .allGather = .reduceScatter → ¬ (ringStage C i k r s).carries x) ∧ H r x j

/-- The first `d` steps of phase number `i` on channel `k`. -/
def run (C : Collective) (i k : Nat) (H : Contents) : Nat → Contents
  | 0 => H
  | d + 1 => fun r x j =>
      kept C i k (d + 1) (run C i k H d) r x j ∨ received C i k (d + 1) (run C i k H d) r x j

/-- What the ranks hold at first: a rank of an AllGather has its own block, and a rank of a
reduction has its input for every byte. -/
def initial (C : Collective) (k : Nat) : Contents := fun r x j =>
  j = r ∧ (C.algorithm = .allGather → within C k r x)

/-- What the ranks hold after every phase on channel `k`. -/
def final (C : Collective) (k : Nat) : Contents :=
  (List.range C.algorithm.phases.length).foldl (fun H i => run C i k H (C.n - 1)) (initial C k)

end CollectiveSpec

namespace CollectiveProof

open CollectiveSpec

variable {C : Collective} {ring : List Nat} {i k r b x j d n : Nat}

/-! ## Slices -/

/-- The slices of one channel do not overlap. -/
theorem slice_unique {b' : Nat} (hb : b < C.n) (hb' : b' < C.n)
    (h : within C k b x) (h' : within C k b' x) : b = b' := by
  have key : ∀ {o o' : Nat}, o < o' → o' < C.n → within C k o x → ¬ within C k o' x := by
    intro o o' lt lt' h h'
    unfold within slice at h h'
    have step : ∀ m, (o + 1) * m ≤ o' * m := fun m => Nat.mul_le_mul_right m lt
    cases rule : C.chunk
    case uniformFloor =>
      simp only [rule] at h h'
      generalize uniform C.total C.n C.c = m at h h'
      have : (o * C.c + k + 1) * m ≤ (o' * C.c + k) * m := by
        apply Nat.mul_le_mul_right
        rcases Nat.eq_zero_or_pos C.c with z | pos
        · simp [Collective.c, Collective.rings] at z
          split at z <;> simp_all
        · have := step C.c; rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    all_goals
      simp only [rule, block, show ¬ o + 1 = C.n by omega, ite_false] at h h'
      have := step (C.total / C.n); rw [Nat.add_mul, Nat.one_mul] at this; omega
  rcases Nat.lt_trichotomy b b' with lt | eq | lt
  · exact absurd h' (key lt hb' h)
  · exact eq
  · exact absurd h (key lt hb h')

/-! ## Distances on the ring -/

/-- How many positions position `p` is after position `q`. -/
def ahead (n q p : Nat) : Nat := if q ≤ p then p - q else p + n - q

theorem ahead_lt {q p : Nat} (hq : q < n) (hp : p < n) : ahead n q p < n := by
  unfold ahead; split <;> omega

theorem wrap {a : Nat} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ahead_prev (h : orders n ring) (hr : r < n) (q : Nat) (hq : q < n) :
    ahead n q (posOf ring (prev ring n r)) =
      if ahead n q (posOf ring r) = 0 then n - 1 else ahead n q (posOf ring r) - 1 := by
  have := posOf_lt h hr
  rw [posOf_prev h hr, wrap (by omega)]
  unfold ahead; split <;> split <;> split <;> split <;> omega

theorem posOf_inj (h : orders n ring) {a b : Nat} (ha : a < n) (hb : b < n)
    (e : posOf ring a = posOf ring b) : a = b := by
  rw [← rankAt_posOf h ha, ← rankAt_posOf h hb, e]

theorem ahead_zero (h : orders n ring) (hj : j < n) (hr : r < n) :
    ahead n (posOf ring j) (posOf ring r) = 0 ↔ j = r := by
  have := posOf_lt h hj; have := posOf_lt h hr
  refine ⟨fun e => posOf_inj h hj hr ?_, fun e => by simp [ahead, e]⟩
  unfold ahead at e; split at e <;> omega

/-- The rank that sends to `r` is its predecessor. -/
theorem next_iff (h : orders n ring) {q : Nat} (hq : q < n) (hr : r < n) :
    next ring n q = r ↔ q = prev ring n r := by
  have pq := posOf_lt h hq; have pr := posOf_lt h hr
  constructor
  · intro e
    refine posOf_inj h hq (prev_lt h hr) ?_
    rw [posOf_prev h hr, ← e, next, posOf_rankAt h (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
      show posOf ring q + 1 + (n - 1) = posOf ring q + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt pq]
  · rintro rfl
    rw [next, posOf_prev h hr, Nat.mod_add_mod,
      show posOf ring r + (n - 1) + 1 = posOf ring r + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt pr, rankAt_posOf h hr]

/-- The number of AllGather steps before rank `r` holds block `b`: the distance from the first
holder of the block. -/
def wait (a : Algorithm) (n : Nat) (ring : List Nat) (r b : Nat) : Nat :=
  if a = .allReduce then
    (if ahead n (posOf ring b) (posOf ring r) = n - 1 then 0 else ahead n (posOf ring b) (posOf ring r) + 1)
  else ahead n (posOf ring b) (posOf ring r)

/-- In step `s` of a reduce-scatter a rank sends the block `s - 1` positions back. -/
theorem owner_reduce (h : orders n ring) {a : Algorithm} (ha : .reduceScatter ∈ a.phases)
    (hr : r < n) (hb : b < n) {s : Nat} (s1 : 1 ≤ s) (sn : s < n) :
    owner ring n a .reduceScatter r s = b ↔ ahead n (posOf ring b) (posOf ring r) = s - 1 := by
  have pb := posOf_lt h hb; have pr := posOf_lt h hr
  have o : offset a .reduceScatter = 1 := by cases a <;> rfl
  rw [owner_closed h a _ (List.ne_nil_of_mem ha) ha hr s1 sn, o]
  have e : rankAt ring ((posOf ring r + n - s + 1) % n) = b ↔
      (posOf ring r + n - s + 1) % n = posOf ring b :=
    ⟨fun e => by rw [← e, posOf_rankAt h (Nat.mod_lt _ (by omega))], fun e => by
      rw [e, rankAt_posOf h hb]⟩
  rw [e, wrap (by omega)]
  unfold ahead; split <;> split <;> omega

/-- In step `s` of an AllGather a rank sends the block it has held for the shortest time. -/
theorem owner_gather (h : orders n ring) {a : Algorithm} (ha : .allGather ∈ a.phases)
    (hr : r < n) (hb : b < n) {s : Nat} (s1 : 1 ≤ s) (sn : s < n) :
    owner ring n a .allGather r s = b ↔ wait a n ring r b = s - 1 := by
  have pb := posOf_lt h hb; have pr := posOf_lt h hr
  rw [owner_closed h a _ (List.ne_nil_of_mem ha) ha hr s1 sn]
  have e : ∀ v, rankAt ring (v % n) = b ↔ v % n = posOf ring b := fun v =>
    ⟨fun e => by rw [← e, posOf_rankAt h (Nat.mod_lt _ (by omega))], fun e => by
      rw [e, rankAt_posOf h hb]⟩
  rw [e]
  by_cases re : a = .allReduce
  · subst re
    simp only [offset, wait, ite_true]
    rcases Nat.lt_or_ge (posOf ring r + n - s + 2) (2 * n) with lt | ge
    · rw [wrap lt]; unfold ahead; split <;> split <;> split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      unfold ahead; split <;> split <;> omega
  · have o : offset a .allGather = 1 := by cases a <;> simp_all [offset]
    simp only [o, wait, re, ite_false]
    rw [wrap (by omega)]
    unfold ahead; split <;> split <;> omega

theorem wait_prev (h : orders n ring) (a : Algorithm) (hr : r < n) (hb : b < n)
    (pos : wait a n ring r b ≠ 0) :
    wait a n ring (prev ring n r) b = wait a n ring r b - 1 := by
  have := ahead_lt (posOf_lt h hb) (posOf_lt h hr)
  unfold wait at pos ⊢
  simp only [ahead_prev h hr _ (posOf_lt h hb)]
  split at pos
  · simp only [ite_true, *]; split at pos <;> split <;> split <;> omega
  · simp only [*, ite_false]

/-! ## One step -/

/-- The ring of channel `k`. -/
abbrev ringOf (C : Collective) (k : Nat) : List Nat := C.rings.getD k []

theorem ordered (ok : admits C) (hk : k < C.c) : orders C.n (ringOf C k) := by
  obtain ⟨-, -, -, perm, -⟩ := ok
  unfold ringOf Collective.c Collective.rings at *
  split at hk
  · have : k = 0 := by simpa using hk
    subst this; simp [*, orders]
  · rename_i ne
    simp only [ne, ite_false]
    refine (perm ne).2 _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk

theorem carries_iff (hb : b < C.n) (inside : within C k b x) {ph : Phase}
    (hph : C.algorithm.phases.getD i .allGather = ph) {q s : Nat}
    (lt : owner (ringOf C k) C.n C.algorithm ph q s < C.n) :
    (ringStage C i k q s).carries x ↔ owner (ringOf C k) C.n C.algorithm ph q s = b := by
  subst hph
  change within C k _ x ↔ _
  exact ⟨fun h => slice_unique lt hb h inside, fun e => e ▸ inside⟩

/-- A rank receives its predecessor's message. -/
theorem received_iff (h : orders C.n (ringOf C k)) (hr : r < C.n) {s : Nat} {H : Contents} :
    received C i k s H r x j ↔
      (ringStage C i k (prev (ringOf C k) C.n r) s).carries x ∧ H (prev (ringOf C k) C.n r) x j := by
  constructor
  · rintro ⟨q, hq, target, rest⟩
    cases (next_iff h hq hr).mp target
    exact rest
  · intro rest
    exact ⟨_, prev_lt h hr, (next_iff h (prev_lt h hr) hr).mpr rfl, rest⟩

/-! ## Reduce-scatter -/

/-- After `d` steps of a reduce-scatter a rank has no part of the blocks up to `d - 1` positions
back. Its value for the block `d` positions back has the inputs of the last `d + 1` ranks. For
every other block it has its own input. -/
theorem reduced (h : orders C.n (ringOf C k)) (hi : C.algorithm.phases.getD i .allGather = .reduceScatter)
    (mem : .reduceScatter ∈ C.algorithm.phases) {H : Contents}
    (first : ∀ r x j, H r x j ↔ j = r) :
    ∀ d, d < C.n → ∀ r < C.n, ∀ b < C.n, ∀ x, within C k b x → ∀ j < C.n,
      (run C i k H d r x j ↔
        d ≤ ahead C.n (posOf (ringOf C k) b) (posOf (ringOf C k) r) ∧
        (j = r ∨ ahead C.n (posOf (ringOf C k) b) (posOf (ringOf C k) r) = d ∧
          ahead C.n (posOf (ringOf C k) j) (posOf (ringOf C k) r) ≤ d)) := by
  intro d
  induction d with
  | zero =>
    intro _ r hr b hb x inside j hj
    simp only [run, first, Nat.zero_le, true_and, Nat.le_zero, ahead_zero h hj hr]
    exact ⟨.inl, fun e => e.elim id (·.2)⟩
  | succ d ih =>
    intro hd r hr b hb x inside j hj
    have hp := prev_lt h hr
    have own := fun q hq => owner_lt (r := q) h C.algorithm _ mem hq (by omega : 1 ≤ d + 1) hd
    simp only [run, kept, received_iff h hr, hi, true_implies,
      carries_iff hb inside hi (own _ hr), carries_iff hb inside hi (own _ hp),
      owner_reduce h mem hr hb (by omega) hd, owner_reduce h mem hp hb (by omega) hd,
      ih (by omega) r hr b hb x inside j hj, ih (by omega) _ hp b hb x inside j hj,
      ahead_prev h hr _ (posOf_lt h hb), ahead_prev h hr _ (posOf_lt h hj)]
    have := ahead_lt (posOf_lt h hb) (posOf_lt h hr)
    have := ahead_lt (posOf_lt h hj) (posOf_lt h hr)
    have self : j = prev (ringOf C k) C.n r ↔
        ahead C.n (posOf (ringOf C k) j) (posOf (ringOf C k) r) = 1 ∨
          C.n = 1 ∧ j = r := by
      rw [← ahead_zero h hj hp, ahead_prev h hr _ (posOf_lt h hj)]
      split
      · omega
      · omega
    have zero := ahead_zero h hj hr
    rw [self]
    generalize ahead C.n (posOf (ringOf C k) b) (posOf (ringOf C k) r) = u at *
    generalize ahead C.n (posOf (ringOf C k) j) (posOf (ringOf C k) r) = v at *
    by_cases e : j = r <;> simp only [e, true_or, false_or, and_true, iff_true, iff_false] at zero ⊢ <;>
      split <;> try split <;> omega
    all_goals omega

/-! ## AllGather -/

/-- After `d` steps of an AllGather a rank has the blocks whose first holder is at most `d`
positions back, unchanged. -/
theorem gathered (h : orders C.n (ringOf C k)) (hi : C.algorithm.phases.getD i .allGather = .allGather)
    (mem : .allGather ∈ C.algorithm.phases) {H : Contents} {K : Nat → Nat → Prop}
    (first : ∀ r < C.n, ∀ b < C.n, ∀ x, within C k b x → ∀ j < C.n,
      (H r x j ↔ wait C.algorithm C.n (ringOf C k) r b = 0 ∧ K b j)) :
    ∀ d, d < C.n → ∀ r < C.n, ∀ b < C.n, ∀ x, within C k b x → ∀ j < C.n,
      (run C i k H d r x j ↔ wait C.algorithm C.n (ringOf C k) r b ≤ d ∧ K b j) := by
  intro d
  induction d with
  | zero =>
    intro _ r hr b hb x inside j hj
    simp only [run, first r hr b hb x inside j hj, Nat.le_zero]
  | succ d ih =>
    intro hd r hr b hb x inside j hj
    have hp := prev_lt h hr
    have own := owner_lt h C.algorithm _ mem hp (by omega : 1 ≤ d + 1) hd
    simp only [run, kept, received_iff h hr, hi, carries_iff hb inside hi own,
      owner_gather h mem hp hb (by omega) hd, reduceCtorEq, false_implies, true_and,
      ih (by omega) r hr b hb x inside j hj, ih (by omega) _ hp b hb x inside j hj]
    by_cases zero : wait C.algorithm C.n (ringOf C k) r b = 0
    · simp only [zero, Nat.zero_le, true_and]
      constructor
      · rintro (h | h)
        · exact h
        · exact h.2.2
      · exact .inl
    · rw [wait_prev h _ hr hb zero]
      constructor
      · rintro (⟨a, c⟩ | ⟨a, _, c⟩)
        · exact ⟨by omega, c⟩
        · exact ⟨by omega, c⟩
      · rintro ⟨a, c⟩
        by_cases e : wait C.algorithm C.n (ringOf C k) r b ≤ d
        · exact .inl ⟨e, c⟩
        · exact .inr ⟨by omega, by omega, c⟩

theorem wait_lt (h : orders n ring) (a : Algorithm) (hr : r < n) (hb : b < n) :
    wait a n ring r b ≤ n - 1 := by
  have := ahead_lt (posOf_lt h hb) (posOf_lt h hr)
  unfold wait; split
  · split <;> omega
  · omega

/-! ## The results -/

/-- After a reduce-scatter a rank has the reduction of the next rank's block, and no part of any
other block. -/
theorem last_reduce (h : orders C.n (ringOf C k)) (hi : C.algorithm.phases.getD i .allGather = .reduceScatter)
    (mem : .reduceScatter ∈ C.algorithm.phases) {H : Contents} (first : ∀ r x j, H r x j ↔ j = r)
    (hr : r < C.n) (hb : b < C.n) (inside : within C k b x) (hj : j < C.n) :
    run C i k H (C.n - 1) r x j ↔ b = next (ringOf C k) C.n r := by
  rw [reduced h hi mem first _ (by omega) r hr b hb x inside j hj, eq_comm (a := b), next_iff h hr hb,
    ← ahead_zero h hr (prev_lt h hb), posOf_prev h hb]
  have pb := posOf_lt h hb; have pr := posOf_lt h hr; have pj := posOf_lt h hj
  have := ahead_lt pj pr
  have e : ahead C.n (posOf (ringOf C k) r) ((posOf (ringOf C k) b + (C.n - 1)) % C.n) = 0 ↔
      ahead C.n (posOf (ringOf C k) b) (posOf (ringOf C k) r) = C.n - 1 := by
    rw [wrap (by omega)]; unfold ahead; split <;> split <;> split <;> omega
  rw [e]
  have := ahead_lt pb pr
  constructor
  · rintro ⟨a, _⟩; omega
  · intro a; exact ⟨by omega, .inr ⟨a, by omega⟩⟩

/-- **Every rank of a ring all-reduce ends with the reduction of all inputs**, for every byte that
the ring carries. -/
theorem all_reduce (ok : admits C) (alg : C.algorithm = .allReduce) (hk : k < C.c)
    (hr : r < C.n) (hb : b < C.n) (inside : within C k b x) (hj : j < C.n) : final C k r x j := by
  have h := ordered ok hk
  have phases : C.algorithm.phases = [.reduceScatter, .allGather] := by rw [alg]; rfl
  have first : ∀ r x j, initial C k r x j ↔ j = r := by simp [initial, alg]
  simp only [final, phases, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  refine (gathered (i := 1) (K := fun _ _ => True) h (by simp [phases]) (by simp [phases]) ?_ _ (by omega)
    r hr b hb x inside j hj).mpr ⟨wait_lt h _ hr hb, trivial⟩
  intro r hr b hb x inside j hj
  rw [last_reduce h (by simp [phases]) (by simp [phases]) first hr hb inside hj, eq_comm,
    next_iff h hr hb, ← ahead_zero h hr (prev_lt h hb), posOf_prev h hb]
  have pb := posOf_lt h hb; have pr := posOf_lt h hr
  rw [wrap (by omega)]
  simp only [wait, alg, ite_true, and_true]
  unfold ahead; split <;> split <;> split <;> (try split) <;> omega

/-- **Every rank of a ring reduce-scatter ends with one block, reduced over all inputs**: the
block of the next rank on the ring. -/
theorem reduce_scatter (ok : admits C) (alg : C.algorithm = .reduceScatter) (hk : k < C.c)
    (hr : r < C.n) (hb : b < C.n) (inside : within C k b x) (hj : j < C.n) :
    final C k r x j ↔ b = next (ringOf C k) C.n r := by
  have phases : C.algorithm.phases = [.reduceScatter] := by rw [alg]; rfl
  simp only [final, phases, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_cons, List.foldl_nil]
  exact last_reduce (ordered ok hk) (by simp [phases]) (by simp [phases]) (by simp [initial, alg])
    hr hb inside hj

/-- **Every rank of a ring AllGather ends with every rank's block.** -/
theorem all_gather (ok : admits C) (alg : C.algorithm = .allGather) (hk : k < C.c)
    (hr : r < C.n) (hb : b < C.n) (inside : within C k b x) (hj : j < C.n) :
    final C k r x j ↔ j = b := by
  have h := ordered ok hk
  have phases : C.algorithm.phases = [.allGather] := by rw [alg]; rfl
  simp only [final, phases, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_cons, List.foldl_nil]
  refine (gathered (i := 0) (K := fun b j => j = b) h (by simp [phases]) (by simp [phases]) ?_ _ (by omega)
    r hr b hb x inside j hj).trans (and_iff_right (wait_lt h _ hr hb))
  intro r hr b hb x inside j hj
  simp only [initial, wait, alg, reduceCtorEq, ite_false, ahead_zero h hb hr, true_implies]
  constructor
  · rintro ⟨rfl, own⟩
    have := slice_unique hb hr inside own
    exact ⟨this, this.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, inside⟩

/-- A reduce-scatter step never adds an input that the rank already has. -/
theorem reduced_once (ok : admits C) (hk : k < C.c)
    (hi : C.algorithm.phases.getD i .allGather = .reduceScatter)
    (mem : .reduceScatter ∈ C.algorithm.phases) (hd : d + 1 < C.n)
    (hr : r < C.n) (hb : b < C.n) (inside : within C k b x) (hj : j < C.n) :
    let H := run C i k (fun r _ j => j = r) d
    ¬ (kept C i k (d + 1) H r x j ∧ received C i k (d + 1) H r x j) := by
  have h := ordered ok hk
  have hp := prev_lt h hr
  have own := fun q hq => owner_lt (r := q) h C.algorithm _ mem hq (by omega : 1 ≤ d + 1) hd
  have state := reduced h hi mem (H := fun r _ j => j = r) (fun _ _ _ => Iff.rfl) d (by omega)
  simp only [kept, received_iff h hr, hi, true_implies,
    carries_iff hb inside hi (own _ hr), carries_iff hb inside hi (own _ hp),
    owner_reduce h mem hr hb (by omega) hd, owner_reduce h mem hp hb (by omega) hd,
    state r hr b hb x inside j hj, state _ hp b hb x inside j hj,
    ahead_prev h hr _ (posOf_lt h hb)]
  rintro ⟨⟨a, a', e⟩, c, _, f⟩
  have := ahead_lt (posOf_lt h hb) (posOf_lt h hr)
  have e : j = r := by
    rcases e with e | ⟨e, _⟩
    · exact e
    · omega
  subst e
  have zero := (ahead_zero h hr hr).mpr rfl
  rw [← ahead_zero h hr hp, ahead_prev h hr _ (posOf_lt h hr), zero] at f
  simp only [ite_true] at f
  omega

/-! ## Which bytes a ring carries -/

/-- `EqualRemainderLast` puts every byte of the total in one block. -/
theorem equal_covers (rule : C.chunk = .equalRemainderLast) (pos : 0 < C.n) (hx : x < C.total) :
    ∃ b < C.n, within C k b x := by
  have fits : C.n * (C.total / C.n) ≤ C.total := Nat.mul_div_le ..
  simp only [within, slice, rule, block]
  by_cases last : (C.n - 1) * (C.total / C.n) ≤ x
  · refine ⟨C.n - 1, by omega, last, ?_⟩
    rw [ite_eq_left (by omega)]; omega
  · have base : 0 < C.total / C.n := by
      rcases Nat.eq_zero_or_pos (C.total / C.n) with z | p
      · simp [z] at last
      · exact p
    have lt : x / (C.total / C.n) < C.n - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    refine ⟨x / (C.total / C.n), by omega, Nat.div_mul_le_self .., ?_⟩
    rw [ite_eq_right (by omega)]
    have := Nat.lt_div_mul_add (a := x) base
    omega

/-- The bytes that a ring carries under `UniformFloor`: `n` blocks of `c` slices each. -/
def sent (C : Collective) : Nat := C.n * C.c * uniform C.total C.n C.c

/-- `UniformFloor` puts the first `sent C` bytes in one slice each, and no slice has another byte. -/
theorem uniform_covers (rule : C.chunk = .uniformFloor) :
    x < sent C ↔ ∃ k < C.c, ∃ b < C.n, within C k b x := by
  simp only [within, slice, rule, sent]
  generalize uniform C.total C.n C.c = m
  constructor
  · intro lt
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with z | p
      · simp [z] at lt
      · exact p
    have c0 : 0 < C.c := by
      rcases Nat.eq_zero_or_pos C.c with z | p
      · simp [z] at lt
      · exact p
    have q : x / m < C.n * C.c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
    refine ⟨x / m % C.c, Nat.mod_lt _ c0, x / m / C.c, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact q), ?_⟩
    rw [Nat.div_add_mod']
    have := Nat.div_mul_le_self x m
    have := Nat.lt_div_mul_add (a := x) m0
    omega
  · rintro ⟨k, hk, b, hb, -, lt⟩
    have : (b * C.c + k + 1) * m ≤ C.n * C.c * m := by
      apply Nat.mul_le_mul_right
      have : (b + 1) * C.c ≤ C.n * C.c := Nat.mul_le_mul_right _ hb
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- `UniformFloor` leaves fewer than `n · c` bytes at the end of the total unsent. -/
theorem unsent (pos : 0 < C.n) (hc : 0 < C.c) :
    sent C ≤ C.total ∧ C.total - sent C < C.n * C.c := by
  have e : sent C = C.n * C.c * (C.total / (C.n * C.c)) := by
    rw [sent, uniform, Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod C.total (C.n * C.c)
  have := Nat.mod_lt C.total (Nat.mul_pos pos hc)
  omega

/-- **The bytes that `UniformFloor` does not send keep their first content**: after an all-reduce
or a reduce-scatter each rank still has only its own input there. -/
theorem never_sent (ok : admits C) (rule : C.chunk = .uniformFloor)
    (hk : k < C.c) (hr : r < C.n) (out : sent C ≤ x) :
    final C k r x j ↔ initial C k r x j := by
  have h := ordered ok hk
  have quiet : ∀ i < C.algorithm.phases.length, ∀ q < C.n, ∀ s, 1 ≤ s → s < C.n →
      ¬ (ringStage C i k q s).carries x := by
    intro i hi q hq s s1 sn c
    have mem : C.algorithm.phases.getD i .allGather ∈ C.algorithm.phases := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have := (uniform_covers rule).mpr ⟨k, hk, _, owner_lt h C.algorithm _ mem hq s1 sn, c⟩
    omega
  have still : ∀ i < C.algorithm.phases.length, ∀ H : Contents, ∀ d < C.n, ∀ r < C.n,
      (run C i k H d r x j ↔ H r x j) := by
    intro i hi H d
    induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro hd r hr
      simp only [run, kept, received_iff h hr, quiet i hi _ hr _ (by omega) hd,
        quiet i hi _ (prev_lt h hr) _ (by omega) hd, ih (by omega) r hr, not_false_eq_true,
        implies_true, true_and, false_and, or_false]
  have all : ∀ m ≤ C.algorithm.phases.length,
      ((List.range m).foldl (fun H i => run C i k H (C.n - 1)) (initial C k) r x j ↔
        initial C k r x j) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [still m (by omega) _ _ (by omega) r hr, ih (by omega)]
  exact all _ (Nat.le_refl _)

/-! ## A message carries only what its stage waited for -/

/-- A stage forwards the slice of the message that it waits for. So the bytes it sends are the
bytes that this message delivered. -/
theorem forwards {own inbound : Position} {bytes s : Nat}
    (waits : (ringStage C i k r s).waits = .previous own inbound bytes)
    (hi : i < C.algorithm.phases.length) :
    ∃ i', C.algorithm.phases.getD i' .allGather = inbound.phase ∧
      inbound.rank = prev (ringOf C k) C.n r ∧ inbound.channel = k ∧
      (ringStage C i' k inbound.rank inbound.step).offset = (ringStage C i k r s).offset ∧
      (ringStage C i' k inbound.rank inbound.step).bytes = (ringStage C i k r s).bytes := by
  have start' : ∀ s, s ≤ 1 → ∀ ring n a ph r, owner ring n a ph r s = start ring n a ph r := by
    intro s hs; obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    all_goals intros; rfl
  simp only [ringStage] at waits
  split at waits
  · injection waits with _ e _; subst e
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    exact ⟨i, rfl, rfl, rfl, rfl, rfl⟩
  · split at waits
    · injection waits with _ e _; subst e
      have alg : C.algorithm = .allReduce ∧ i = 1 := by
        cases a : C.algorithm <;> simp only [a, Algorithm.phases, List.length_cons, List.length_nil] at hi <;>
          first | (exact ⟨rfl, by omega⟩) | omega
      obtain ⟨alg, rfl⟩ := alg
      have same : owner (ringOf C k) C.n C.algorithm .allGather r s =
          owner (ringOf C k) C.n C.algorithm .reduceScatter (prev (ringOf C k) C.n r) (C.n - 1) := by
        rw [start' s (by omega), alg]; rfl
      refine ⟨0, by simp [alg, Algorithm.phases], rfl, rfl, ?_, ?_⟩ <;>
        simp only [ringStage, alg, Algorithm.phases, List.getD_cons_zero, List.getD_cons_succ] at same ⊢ <;>
        rw [same]
    · cases waits

/-! ## Two cases that meet the hypotheses -/

/-- Three ranks, fourteen bytes, two rings in opposite order. -/
def twoRings : Collective where
  algorithm := .allReduce
  n := 3
  total := 14
  chunk := .uniformFloor
  channels := [[0, 1, 2], [2, 1, 0]]
  pairs := []

/-- Four ranks, ten bytes, one ring in rank order. -/
def oneRing (a : Algorithm) : Collective where
  algorithm := a
  n := 4
  total := 10
  chunk := .equalRemainderLast
  channels := []
  pairs := []

theorem twoRings_admitted : admits twoRings := by
  refine ⟨by decide, by decide, by decide, fun _ => ⟨rfl, ?_⟩, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  intro ring mem
  simp only [twoRings, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> unfold orders <;> decide

theorem oneRing_admitted : admits (oneRing .allReduce) ∧ admits (oneRing .reduceScatter) ∧
    admits (oneRing .allGather) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, fun h => absurd rfl h, by decide, by decide, by decide,
      by decide, by decide, by decide⟩

/-- The two rings reduce bytes 0 to 11 at every rank. Bytes 12 and 13 are not sent: SimAI's rule
drops them, and each rank has only its own input there. -/
theorem twoRings_data : sent twoRings = 12 ∧
    (∀ x < 12, ∃ k < 2, ∀ r < 3, ∀ j < 3, final twoRings k r x j) ∧
    ∀ k < 2, ∀ r < 3, ∀ x ≥ 12, ∀ j, final twoRings k r x j ↔ j = r := by
  refine ⟨by decide, fun x hx => ?_, fun k hk r hr x hx j => ?_⟩
  · obtain ⟨k, hk, b, hb, inside⟩ := (uniform_covers (C := twoRings) rfl).mp hx
    exact ⟨k, hk, fun r hr j hj => all_reduce twoRings_admitted rfl hk hr hb inside hj⟩
  · rw [never_sent twoRings_admitted rfl hk hr hx]
    simp [initial, twoRings]

/-- One ring reduces all ten bytes at every rank, gathers every block, and leaves rank 0 with
block 1 after a reduce-scatter. -/
theorem oneRing_data : (∀ x < 10, ∀ r < 4, ∀ j < 4, final (oneRing .allReduce) 0 r x j) ∧
    (∀ x < 10, ∃ b < 4, ∀ r < 4, ∀ j < 4, final (oneRing .allGather) 0 r x j ↔ j = b) ∧
    ∀ j < 4, final (oneRing .reduceScatter) 0 0 2 j := by
  refine ⟨fun x hx r hr j hj => ?_, fun x hx => ?_, fun j hj => ?_⟩
  · obtain ⟨b, hb, inside⟩ := equal_covers (C := oneRing .allReduce) (k := 0) rfl (by decide) hx
    exact all_reduce oneRing_admitted.1 rfl (by decide) hr hb inside hj
  · obtain ⟨b, hb, inside⟩ := equal_covers (C := oneRing .allGather) (k := 0) rfl (by decide) hx
    exact ⟨b, hb, fun r hr j hj => all_gather oneRing_admitted.2.2 rfl (by decide) hr hb inside hj⟩
  · exact (reduce_scatter (b := 1) oneRing_admitted.2.1 rfl (by decide) (by decide) (by decide)
      (by unfold within; decide) hj).mpr (by decide)

end CollectiveProof
