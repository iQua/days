import Proof.Fel.Insert

/-! # Minimum selection, scatter and floor safety for a radix pull -/

namespace FelProof

open DaysExecutor

def bin (xs : Entries) (b : Nat) : List Event :=
  (xs.filter fun x => x.1 == b).map Prod.snd

def otherBins (xs : Entries) (b : Nat) : Entries :=
  xs.filter fun x => !(x.1 == b)

def times (xs : Entries) (b : Nat) := (bin xs b).map fun e => e.key.timeNs

/-- A set occupancy bit disambiguates the largest timestamp from an empty bin. -/
def cachedMin (xs : Entries) (b : Nat) : Nat :=
  (times xs b).min?.getD (2^64 - 1)

/-- Reading the minimum set bit, then the cached minimum for that bit. -/
def lowest (xs : Entries) : Option (Nat × Nat) :=
  (xs.map Prod.fst).min?.map fun b => (b, cachedMin xs b)

variable {xs : Entries} {q : Layout} {p : List Event} {b t : Nat}

theorem mem_bin (xs : Entries) (b : Nat) (e : Event) :
    e ∈ bin xs b ↔ (b, e) ∈ xs := by
  simp [bin, List.mem_map, List.mem_filter]

theorem mem_times (xs : Entries) (b t : Nat) :
    t ∈ times xs b ↔ ∃ e, (b,e) ∈ xs ∧ e.key.timeNs = t := by
  simp only [times, List.mem_map, mem_bin]

theorem mem_other (xs : Entries) (b : Nat) (x : Nat × Event) :
    x ∈ otherBins xs b ↔ x ∈ xs ∧ x.1 ≠ b := by
  simp [otherBins]

@[simp] theorem lowest_none : lowest xs = none ↔ xs = [] := by
  simp [lowest, List.min?_eq_none_iff]

structure First (xs : Entries) (b t : Nat) : Prop where
  hit : ∃ e, (b,e) ∈ xs ∧ e.key.timeNs = t
  first : ∀ x ∈ xs, b ≤ x.1
  least : ∀ e, (b,e) ∈ xs → t ≤ e.key.timeNs

theorem lowest_spec (h : lowest xs = some (b,t)) : First xs b t := by
  obtain ⟨j, hj, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨existsIndex, minIndex⟩ := List.min?_eq_some_iff.mp hj
  obtain ⟨⟨i,a⟩, ha, rfl⟩ := List.mem_map.mp existsIndex
  have ha' := (mem_times xs i a.key.timeNs).mpr ⟨a, ha, rfl⟩
  cases ht : (times xs i).min? with
  | none => simp [List.min?_eq_none_iff.mp ht] at ha'
  | some u =>
    obtain ⟨existsTime, minTime⟩ := List.min?_eq_some_iff.mp ht
    simp only [cachedMin, ht, Option.getD_some]
    exact ⟨(mem_times ..).mp existsTime, fun x hx => minIndex _ (List.mem_map_of_mem hx),
      fun e he => minTime _ ((mem_times ..).mpr ⟨e, he, rfl⟩)⟩

theorem First.at_index (m : First q.later b t) (s : Shape q) :
    q.base < t ∧ bucket q.base t = b ∧ b < 64 := by
  obtain ⟨e, he, rfl⟩ := m.hit
  obtain ⟨_, _, lo, _, idx⟩ := s.future _ he
  exact ⟨lo, idx.symm, s.bin_range he⟩

theorem First.higher (m : First q.later b t) (s : Shape q)
    (x : Nat × Event) (h : x ∈ otherBins q.later b) :
    t < x.2.key.timeNs ∧ bucket t x.2.key.timeNs = x.1 := by
  obtain ⟨mem, ne⟩ := (mem_other ..).mp h
  obtain ⟨_, _, later, _, idx⟩ := s.future _ mem
  obtain ⟨lo, eq, _⟩ := m.at_index s
  have lt := Nat.lt_of_le_of_ne (m.first x mem) (Ne.symm ne)
  rw [← eq, idx] at lt
  exact (pull_stable lo later lt).imp_right fun h => h.trans idx.symm

theorem First.all (m : First q.later b t) (s : Shape q) (x : Nat × Event)
    (h : x ∈ q.later) : t ≤ x.2.key.timeNs := by
  by_cases same : x.1 = b
  · exact m.least _ (by rw [← same]; exact h)
  · exact (m.higher s x ((mem_other ..).mpr ⟨h,same⟩)).1.le

/-- The large-buffer path may reuse a destination only below the drained
    bucket. The small and large paths visit the same destinations. -/
theorem First.destination (m : First q.later b t) (s : Shape q) (e : Event)
    (h : e ∈ bin q.later b) :
    e.key.timeNs = t ∨ (t < e.key.timeNs ∧ bucket t e.key.timeNs < b) := by
  have he := (mem_bin ..).mp h
  obtain ⟨lo, eq, _⟩ := m.at_index s
  have idx : b = bucket q.base e.key.timeNs := (s.future _ he).2.2.2.2
  rcases Nat.eq_or_lt_of_le (m.least e he) with same | gt
  · exact Or.inl same.symm
  · exact Or.inr ⟨gt, (pull_down lo gt (idx.symm.trans eq.symm)).trans_eq eq⟩

def reset (q : Layout) (b t : Nat) : Layout :=
  { floor := some t, timers := q.timers, later := otherBins q.later b }

def pull (q : Layout) (b t : Nat) : Layout :=
  scatter (reset q b t) (bin q.later b)

theorem pull_shape (r : Shape q) (emptyHeap : q.heap = []) (m : First q.later b t)
    (buffer : List Event) (drained : buffer.Perm (bin q.later b))
    (safe : ∀ e ∈ q.timers, t ≤ e.key.timeNs) :
    let next := scatter (reset q b t) buffer
    Shape next ∧ next.contents.Perm q.contents ∧ next.floor = some t ∧ next.heap ≠ [] := by
  dsimp only
  have sh : Shape (reset q b t) := by
    refine ⟨.nil, r.timers, by simp [reset], fun e he => ⟨(r.timeout e he).1, safe e he⟩, ?_⟩
    intro x hx
    obtain ⟨_, tag, _, fits, _⟩ := r.future x ((mem_other ..).mp hx).1
    obtain ⟨lt, eq⟩ := m.higher r x hx
    exact ⟨by simp [reset], tag, lt, fits, eq.symm⟩
  obtain ⟨shape, floor, perm⟩ := scatter_spec sh buffer (by
    intro e he
    have eh := (mem_bin ..).mp (drained.subset he)
    exact ⟨m.least _ eh, (r.future _ eh).2.2.2.1⟩)
  have all : (buffer ++ (otherBins q.later b).map Prod.snd).Perm
      (q.later.map Prod.snd) := by
    refine (drained.append_right _).trans ?_
    simpa only [List.map_append, bin, otherBins] using
      (List.filter_append_perm (fun x => x.1 == b) q.later).map Prod.snd
  have pm : (scatter (reset q b t) buffer).contents.Perm q.contents := by
    change List.Perm (scatter (reset q b t) buffer).contents (q.heap ++ (q.timers ++ q.later.map Prod.snd))
    rw [emptyHeap, List.nil_append]
    exact perm.trans ((List.perm_append_comm_assoc _ q.timers _).trans
      (all.append_left q.timers))
  have fl : (scatter (reset q b t) buffer).floor = some t := floor
  refine ⟨shape, pm, fl, ?_⟩
  obtain ⟨e, he, time⟩ := m.hit
  have mem : e ∈ (scatter (reset q b t) buffer).contents :=
    perm.symm.subset (List.mem_append_left _ (drained.symm.subset ((mem_bin ..).mpr he)))
  intro no
  simp only [Layout.contents, no, List.nil_append, List.mem_append, List.mem_map] at mem
  rcases mem with timer | ⟨x,hx,rfl⟩
  · exact (r.future _ he).2.1 (shape.timeout e timer).1
  · have later : (scatter (reset q b t) buffer).base < x.2.key.timeNs := (shape.future x hx).2.2.1
    simp [Layout.base, fl, time] at later

theorem pull_permutation (r : Rep q p) (emptyHeap : q.heap = []) (m : First q.later b t)
    (buffer : List Event) (drained : buffer.Perm (bin q.later b))
    (safe : ∀ e ∈ q.timers, t ≤ e.key.timeNs) :
    let next := scatter (reset q b t) buffer
    Rep next p ∧ next.floor = some t ∧ next.heap ≠ [] := by
  obtain ⟨shape, perm, floor, filled⟩ := pull_shape r.toShape emptyHeap m buffer drained safe
  exact ⟨⟨shape, r.valid, perm.trans r.perm, r.fits, fun h => by simp [floor] at h⟩, floor, filled⟩

theorem pull_rep (r : Rep q p) (emptyHeap : q.heap = []) (m : First q.later b t)
    (safe : ∀ e ∈ q.timers, t ≤ e.key.timeNs) :
    Rep (pull q b t) p ∧ (pull q b t).floor = some t ∧ (pull q b t).heap ≠ [] :=
  pull_permutation r emptyHeap m _ (.refl _) safe

end FelProof
