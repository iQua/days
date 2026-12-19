import Proof.Endpoints.KeyOrder
import Proof.Endpoints.AssemblySpec

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile FlowSpec
open scoped Classical

-- AssemblySpec uses the core lexicographic order on lists.
attribute [local instance 2000] List.instLE

variable {α β : Type}

def Decoded (decode : α → Option β) (raw : List α) (sem : List β) : Prop :=
  raw.map decode = sem.map some

def SortedBy (cmp : α → α → Result Ordering) (ys : List α) : Prop :=
  ys.Pairwise fun a b => ∃ o, cmp a b = ok o ∧ o ≠ .gt

/-- A permutation of fully resolved declarations has no missing lookups. -/
private theorem permuted {decode : α → Option β} {xs ys : List α} {sem : List β}
    (dec : Decoded decode xs sem) (perm : ys.Perm xs) :
    Decoded decode ys (ys.filterMap decode) ∧ (ys.filterMap decode).Perm sem := by
  have images := perm.map decode
  rw [show xs.map decode = sem.map some from dec] at images
  constructor
  · unfold Decoded
    rw [List.map_filterMap_some_eq_filter_map_isSome]
    apply (List.filter_eq_self.mpr _).symm
    intro v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (images.mem_iff.mp hv)
    rfl
  · simpa [List.filterMap_map, Function.comp_def] using images.filterMap id

/-- Each run starts at zero and advances once for every equal declaration. -/
inductive Runs (decode : α → Option β) :
    Option α → Nat → List α → List (β × Nat) → Prop where
  | done {last n} : Runs decode last n [] []
  | step {last n x xs key d rest} :
      decode x = some key →
      (if last = some x then d = n + 1 else d = 0) →
      Runs decode (some x) d xs rest →
      Runs decode last n (x :: xs) ((key, d) :: rest)

structure Cursor (decode : α → Option β) (keys : List α) (i : Nat) (prev : U64)
    (todo : List (β × Nat)) : Prop where
  bound : i ≤ keys.length
  room : prev.val ≤ i
  runs : Runs decode (if i = 0 then none else keys[i - 1]?) prev.val (keys.drop i) todo

theorem Cursor.finished {decode : α → Option β} {keys : List α} {i : Nat} {prev : U64}
    {todo : List (β × Nat)} (cur : Cursor decode keys i prev todo) (stop : i = keys.length) :
    todo = [] := by
  have run := cur.runs
  rw [stop, List.drop_length] at run
  cases run
  rfl

section Numbering

variable [DecidableEq β] {decode : α → Option β} {words : β → List Nat}

private inductive Previous (decode : α → Option β) : Option α → Nat → List β → Prop where
  | start : Previous decode none 0 []
  | next {x key} (hit : decode x = some key) (earlier : List β) :
      Previous decode (some x) (earlier.count key) (key :: earlier)

/-- If the current key differs from the previous one, no earlier declaration
can equal it. Such a declaration would force equality on both sides of the tie. -/
private theorem count_step
    (same : ∀ {x y a b}, decode x = some a → decode y = some b → (x = y ↔ words a = words b))
    {last n hist x k ks} (prior : Previous decode last n hist) (hit : decode x = some k)
    (ordered : (hist.reverse ++ k :: ks).Pairwise fun a b => words a ≤ words b) :
    if last = some x then hist.count k = n + 1 else hist.count k = 0 := by
  cases prior with
  | start => simp
  | @next y a hy earlier =>
    by_cases h : y = x
    · subst y
      rw [hit] at hy
      cases hy
      simp
    · rw [ite_eq_right (by simp [h])]
      apply List.count_eq_zero_of_not_mem
      intro mem
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at ordered
      obtain ⟨_, rest, before⟩ := List.pairwise_append.mp ordered
      have le : words a ≤ words k := (List.pairwise_cons.mp rest).1 k (by simp)
      apply h
      apply (same hy hit).mpr
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact List.le_antisymm le (before k (List.mem_reverse.mpr mem) a (by simp))

private theorem numbered_runs
    (same : ∀ {x y a b}, decode x = some a → decode y = some b → (x = y ↔ words a = words b))
    {last n hist xs ks} (prior : Previous decode last n hist) (dec : Decoded decode xs ks)
    (ordered : (hist.reverse ++ ks).Pairwise fun a b => words a ≤ words b) :
    Runs decode last n xs (numbered hist ks) := by
  induction ks generalizing last n hist xs with
  | nil =>
    have empty : xs = [] := by simpa [Decoded] using dec
    subst xs
    exact .done
  | cons k ks ih =>
    cases xs with
    | nil => simp [Decoded] at dec
    | cons x xs =>
      obtain ⟨hit, rest⟩ := List.cons.inj dec
      rw [numbered]
      refine .step hit (count_step same prior hit ordered) (ih (.next hit hist) rest ?_)
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ordered

private theorem ordered_cursor {cmp : α → α → Result Ordering}
    (cmpWords : ∀ {x y a b}, decode x = some a → decode y = some b →
      cmp x y = ok (compare (words a) (words b)))
    (same : ∀ {x y a b}, decode x = some a → decode y = some b → (x = y ↔ words a = words b))
    {xs ys sem} (dec : Decoded decode xs sem) (perm : ys.Perm xs) (order : SortedBy cmp ys) :
    ∃ ks, Ordered words sem ks ∧ Cursor decode ys 0 0#u64 (numbered [] ks) := by
  obtain ⟨valid, allKeys⟩ := permuted dec perm
  have sorted : (ys.filterMap decode).Pairwise fun a b => words a ≤ words b := by
    apply List.pairwise_filterMap.mpr
    refine List.Pairwise.imp ?_ order
    rintro x y ⟨o, run, h⟩ a ha b hb
    simp only [cmpWords ha hb, ok.injEq] at run
    subst o
    apply List.not_lt.mp
    intro lt
    exact h (by rw [Std.OrientedOrd.eq_swap, (list_before _ _).mpr lt]; rfl)
  exact ⟨_, ⟨allKeys, sorted⟩, Nat.zero_le _, Nat.le_refl _, numbered_runs same .start valid sorted⟩

end Numbering

variable {rs : List RoceTrafficKey}

theorem ordered_sets {xs ys rawSem} (canon : Canonical rs)
    (dec : Decoded (setKey rs) xs rawSem) (perm : ys.Perm xs)
    (order : SortedBy FlowSetKey.Insts.CoreCmpOrd.cmp ys) :
    ∃ ks, Ordered SetKey.words rawSem ks ∧ Cursor (setKey rs) ys 0 0#u64 (numbered [] ks) :=
  ordered_cursor (set_cmp canon) (set_eq_iff canon) dec perm order

theorem ordered_explicit {xs ys rawSem} (canon : Canonical rs)
    (dec : Decoded (explicitKey rs) xs rawSem) (perm : ys.Perm xs)
    (order : SortedBy ExplicitFlowKey.Insts.CoreCmpOrd.cmp ys) :
    ∃ ks, Ordered ExplicitKey.words rawSem ks ∧ Cursor (explicitKey rs) ys 0 0#u64 (numbered [] ks) :=
  ordered_cursor (explicit_cmp canon) (explicit_eq_iff canon) dec perm order

end KeyProof
