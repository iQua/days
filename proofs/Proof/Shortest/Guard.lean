import LeanGuard.Days.EcmpEventLog
import Proof.Shortest.Reverse
import Proof.Rail.Spec
import Batteries.Tactic.OpenPrivate

/-!
# LeanGuard bridge for ShortestPath and shared ECMP graph/BFS foundations

Bridges `lean/LeanGuard/Days/EcmpEventLog.lean` (`verifyFabric`,
`computeReverseDistances`, `shortestNextSwitches`, `pickCandidate`,
`materializeHops`, `popNearest`, `shortestPaths`, `computeFlowRoutes`) to
`ShortestSpec` (`Walk`, `Shortest`, `Disconnected`, `Answer`) and provides the
shared reverse-BFS, next-hop, and fabric-verification theorems reused by the
SimAI ECMP (`Proof.Rail.Guard`) and FatTree ECMP (`Proof.FatTree.Guard`) bridges.
-/

namespace ShortestGuard

open LeanGuard.Days.MechanismEventLog.EcmpLog
open ShortestSpec

open private verifyFabric computeReverseDistances computeReverseDistances.bfs
  materializeHops materializeHops.pairs shortestNextSwitches
  pickCandidate popNearest shortestPaths computeFlowRoutes checkFlowSets
  from LeanGuard.Days.EcmpEventLog

instance : ReflBEq Endpoint where
  rfl {a} := by
    cases a with
    | host id => exact beq_self_eq_true id
    | switch id => exact beq_self_eq_true id

instance : LawfulBEq Endpoint where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> change _ = true at h
    · exact congrArg Endpoint.host (beq_iff_eq.mp h)
    · cases h
    · cases h
    · exact congrArg Endpoint.switch (beq_iff_eq.mp h)

instance : LawfulHashable Endpoint where
  hash_eq a b h := by rw [eq_of_beq h]

instance : Inhabited LinkDecl := ⟨⟨0, .host 0, .host 0, 0, 0⟩⟩

/-! ## 1. Common `Except`, `HashMap`, `Array`, and `List` helpers -/

@[simp] theorem except_pure {ε α : Type} (x : α) : (pure x : Except ε α) = .ok x := rfl
@[simp] theorem except_pure_ctor {ε α : Type} (x : α) : (Except.pure x : Except ε α) = .ok x := rfl

theorem array_size_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!]

theorem array_getElem!_set!_eq {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  rw [getElem!_pos (a.set! i v) i (by rw [array_size_set!]; exact hi)]
  simp [Array.set!, Array.setIfInBounds, hi]

theorem array_getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hNe : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.set! i v) j (by rw [array_size_set!]; exact hj), getElem!_pos a j hj]
    simp only [Array.set!, Array.setIfInBounds]
    split
    · simp [Array.getElem_set, hNe]
    · rfl
  · rw [getElem!_neg (a.set! i v) j (by rw [array_size_set!]; exact hj), getElem!_neg a j hj]

theorem array_toList_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).toList = a.toList.set i v := by
  simp only [Array.set!, Array.setIfInBounds]
  split
  · exact Array.toList_set _ _ _ _
  · rename_i h
    symm
    exact List.set_eq_of_length_le (by rw [Array.length_toList]; omega)

theorem list_set_swap_perm {α : Type} (l : List α) (i j : Nat) (x : α)
    (hi : i < l.length) (hj : j < l.length) :
    ((l.set i l[j]).set j x).Perm (l.set i x) := by
  -- Prove by induction on `l`, reducing `i` and `j`.
  induction l generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ]
        have hj' : j < as.length := by simpa using hj
        -- `(as[j] :: as.set j x).Perm (x :: as)`
        have hSplit : ∀ (bs : List α) (k : Nat) (hk : k < bs.length),
            (bs[k] :: bs.set k x).Perm (x :: bs) := by
          intro bs
          induction bs with
          | nil => intro _ hk; simp at hk
          | cons b bs' ihb =>
            intro k hk
            cases k with
            | zero => exact List.Perm.swap x b bs'
            | succ k =>
              have hk' : k < bs'.length := by simpa using hk
              simp only [List.getElem_cons_succ, List.set_cons_succ]
              exact (List.Perm.swap b bs'[k] _).trans
                ((List.Perm.cons b (ihb k hk')).trans (List.Perm.swap x b bs'))
        exact hSplit as j hj'
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.set_cons_succ, List.set_cons_zero]
        have hi' : i < as.length := by simpa using hi
        -- `(x :: as.set i a).Perm (a :: as.set i x)`
        have hSplit : ∀ (bs : List α) (k : Nat) (hk : k < bs.length),
            (x :: bs.set k a).Perm (a :: bs.set k x) := by
          intro bs
          induction bs with
          | nil => intro _ hk; simp at hk
          | cons b bs' ihb =>
            intro k hk
            cases k with
            | zero => exact List.Perm.swap a x bs'
            | succ k =>
              have hk' : k < bs'.length := by simpa using hk
              simp only [List.set_cons_succ]
              exact (List.Perm.swap b x _).trans
                ((List.Perm.cons b (ihb k hk')).trans (List.Perm.swap a b _))
        exact hSplit as i hi'
      | succ j =>
        simp only [List.getElem_cons_succ, List.set_cons_succ]
        exact List.Perm.cons a (ih i j (by simpa using hi) (by simpa using hj))

theorem hm_contains_iff_isSome {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (a : α) : m.contains a = (m.get? a).isSome := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.contains_eq_isSome_getElem?]

theorem hm_get?_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (k a : α) (v : β) :
    (m.insert k v).get? a = if k == a then some v else m.get? a := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]

theorem hm_getD_eq {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (k : α) (d : β) :
    m.getD k d = (m.get? k).getD d := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getD_eq_getD_getElem?]

theorem hm_mem_iff_isSome_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (a : α) : a ∈ m ↔ (m.get? a).isSome = true := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.mem_iff_isSome_getElem?]

theorem hm_keys_nodup {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) : m.keys.Nodup :=
  (Std.HashMap.distinct_keys (m := m)).imp fun h hEq => by subst hEq; simp at h

theorem nodup_length_le_of_subset {α : Type} {xs ys : List α}
    (hNd : xs.Nodup) (hSub : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hNotIn, hNd'⟩ := List.nodup_cons.mp hNd
    have hxMem : x ∈ ys := hSub List.mem_cons_self
    have hSub' : xs ⊆ ys.erase x := fun y hy => by
      have hNe : y ≠ x := fun h => hNotIn (h ▸ hy)
      exact (List.mem_erase_of_ne hNe).mpr (hSub (List.mem_cons_of_mem x hy))
    have hLe := ih hNd' hSub'
    have hELen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hxMem
    have hPos : 0 < ys.length := List.length_pos_of_mem hxMem
    simp only [List.length_cons]
    omega

theorem hm_toList_fst_nodup {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) : (m.toList.map Prod.fst).Nodup :=
  List.pairwise_map.mpr
    ((Std.HashMap.distinct_keys_toList (m := m)).imp fun h hEq => by simp [hEq] at h)

theorem hm_getElem!_eq {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    [Inhabited β] (m : Std.HashMap α β) (k : α) (v : β) (h : m.get? k = some v) : m[k]! = v := by
  have hMem : k ∈ m := (hm_mem_iff_isSome_get? m k).mpr (by rw [h]; rfl)
  rw [getElem!_pos m k hMem]
  have h1 : m[k]? = some m[k] := Std.HashMap.getElem?_eq_some_getElem hMem
  have h2 : m[k]? = some v := by rwa [← Std.HashMap.get?_eq_getElem?]
  exact Option.some.inj (h1.symm.trans h2)

theorem require_bind_ok_iff {α : Type} (line : Nat) (cond : Bool) (msg : String)
    (k : Unit → Except String α) (a : α) :
    (LeanGuard.Shared.require line cond msg >>= k) = .ok a ↔ cond = true ∧ k () = .ok a := by
  cases cond <;> simp [LeanGuard.Shared.require, bind, Except.bind]

theorem bind_unit_ok_iff {α : Type} (m : Except String Unit) (k : Unit → Except String α) (a : α) :
    (m >>= k) = .ok a ↔ m = .ok () ∧ k () = .ok a := by
  cases m with
  | error e => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

theorem bind_ok_iff {α β : Type} (m : Except String α) (k : α → Except String β) (b : β) :
    (m >>= k) = .ok b ↔ ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

theorem list_forIn_except_eq_id {α σ : Type} (xs : List α) (s : σ) (f : α → σ → σ) :
    (forIn xs s (fun a st => pure (ForInStep.yield (f a st))) : Except String σ) =
      .ok (xs.foldl (fun st a => f a st) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, pure_bind, List.foldl_cons]
    exact ih (f x s)

theorem list_forIn_id_eq_foldl {α σ : Type} (xs : List α) (s : σ) (f : α → σ → σ) :
    (forIn xs s (fun a st => pure (ForInStep.yield (f a st))) : Id σ) =
      xs.foldl (fun st a => f a st) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.foldl_cons]
    exact ih (f x s)

theorem array_forIn_except_eq_foldl {α σ : Type} (xs : Array α) (s : σ) (f : α → σ → σ) :
    (forIn xs s (fun a st => pure (ForInStep.yield (f a st))) : Except String σ) =
      .ok (xs.toList.foldl (fun st a => f a st) s) := by
  rw [← Array.forIn_toList]
  exact list_forIn_except_eq_id xs.toList s f

theorem mergeSort_eq_of_perm_pairwise {α : Type} {le : α → α → Bool} {lt : α → α → Prop}
    (hTrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (hTotal : ∀ a b, le a b = true ∨ le b a = true)
    (hAntisym : ∀ a b, le a b = true → le b a = true → a = b)
    (hLt : ∀ a b, lt a b → le a b = true)
    (xs ys : List α) (hPerm : xs.Perm ys) (hSorted : ys.Pairwise lt) :
    xs.mergeSort le = ys := by
  have h1 := List.pairwise_mergeSort hTrans (fun a b => Bool.or_eq_true _ _ |>.mpr (hTotal a b)) xs
  have h2 := hSorted.imp (fun h => hLt _ _ h)
  have hP := (List.mergeSort_perm xs le).trans hPerm
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => hAntisym a b h1 h2) h1 h2 hP

/-! ## 2. Exact reverse-BFS distance specification for `computeReverseDistances` -/

/-- Directed hop reachability along `Edge` in exactly `d` hops. -/
inductive Reach (Edge : Endpoint → Endpoint → Prop) : Endpoint → Endpoint → Nat → Prop where
  | refl {u} : Reach Edge u u 0
  | step {u v w d} : Edge u v → Reach Edge v w d → Reach Edge u w (d + 1)

/-- `d` is the exact minimum hop distance from `u` to `dest`. -/
def MinDist (Edge : Endpoint → Endpoint → Prop) (u dest : Endpoint) (d : Nat) : Prop :=
  Reach Edge u dest d ∧ ∀ d', Reach Edge u dest d' → d ≤ d'

theorem reach_zero_iff {Edge : Endpoint → Endpoint → Prop} {u dest : Endpoint} :
    Reach Edge u dest 0 ↔ u = dest := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .refl

theorem minDist_zero_iff {Edge : Endpoint → Endpoint → Prop} {u dest : Endpoint} :
    MinDist Edge u dest 0 ↔ u = dest := by
  constructor
  · intro h; exact reach_zero_iff.mp h.1
  · rintro rfl; exact ⟨.refl, fun _ _ => Nat.zero_le _⟩

theorem minDist_unique {Edge : Endpoint → Endpoint → Prop} {u dest : Endpoint} {d1 d2 : Nat}
    (h1 : MinDist Edge u dest d1) (h2 : MinDist Edge u dest d2) : d1 = d2 :=
  Nat.le_antisymm (h1.2 d2 h2.1) (h2.2 d1 h1.1)

theorem minDist_exists_of_reach {Edge : Endpoint → Endpoint → Prop} {u dest : Endpoint} {d : Nat}
    (h : Reach Edge u dest d) : ∃ d', d' ≤ d ∧ MinDist Edge u dest d' := by
  induction d using Nat.strongRecOn generalizing u with
  | _ d ih =>
    by_cases hMin : ∀ d', Reach Edge u dest d' → d ≤ d'
    · exact ⟨d, Nat.le_refl d, h, hMin⟩
    · have hEx : ∃ d', d' < d ∧ Reach Edge u dest d' := by
        by_contra hNo
        apply hMin
        intro d' hd'
        by_contra hLt
        exact hNo ⟨d', by omega, hd'⟩
      obtain ⟨d', hdLt, hdReach⟩ := hEx
      obtain ⟨d'', hd''Le, hd''Min⟩ := ih d' hdLt hdReach
      exact ⟨d'', Nat.le_trans hd''Le (Nat.le_of_lt hdLt), hd''Min⟩

theorem minDist_succ_iff {Edge : Endpoint → Endpoint → Prop} {x dest : Endpoint} {d : Nat} :
    MinDist Edge x dest (d + 1) ↔
      (¬ ∃ k ≤ d, MinDist Edge x dest k) ∧ (∃ u, MinDist Edge u dest d ∧ Edge x u) := by
  constructor
  · rintro ⟨hReach, hMin⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, hRk, _⟩
      have := hMin k hRk
      omega
    · cases hReach with
      | step hEdge hRest =>
        refine ⟨_, ⟨hRest, ?_⟩, hEdge⟩
        intro d' hd'
        have := hMin (d' + 1) (.step hEdge hd')
        omega
  · rintro ⟨hNoLe, u, ⟨hRu, hMu⟩, hEdge⟩
    refine ⟨.step hEdge hRu, ?_⟩
    intro d' hd'
    by_contra hLt
    obtain ⟨k, hkLe, hkMin⟩ := minDist_exists_of_reach hd'
    exact hNoLe ⟨k, by omega, hkMin⟩

theorem minDist_tail_of_ge {Edge : Endpoint → Endpoint → Prop} {x dest : Endpoint} {d k : Nat}
    (h : MinDist Edge x dest k) (hk : d ≤ k) : ∃ y, MinDist Edge y dest d := by
  induction k generalizing x with
  | zero =>
    have : d = 0 := by omega
    subst this
    exact ⟨x, h⟩
  | succ k ih =>
    by_cases hEq : d = k + 1
    · subst hEq; exact ⟨x, h⟩
    · obtain ⟨_, u, hu, _⟩ := minDist_succ_iff.mp h
      exact ih hu (by omega)

/-- The inner predecessor fold of `computeReverseDistances`. -/
private def bfsInnerStep (dist : Nat) (acc : List Endpoint × Std.HashMap Endpoint Nat)
    (pred : Endpoint) : List Endpoint × Std.HashMap Endpoint Nat :=
  if acc.2.contains pred then acc
  else (pred :: acc.1, acc.2.insert pred (dist + 1))

private theorem bfsInner_spec (dist : Nat) (ps : List Endpoint)
    (L : List Endpoint) (M : Std.HashMap Endpoint Nat) :
    let res := ps.foldl (bfsInnerStep dist) (L, M)
    (∀ x k, M.get? x = some k → res.2.get? x = some k) ∧
    (∀ x k, res.2.get? x = some k → M.get? x = some k ∨ (x ∈ ps ∧ M.get? x = none ∧ k = dist + 1)) ∧
    (∀ x, x ∈ ps → M.get? x = none → res.2.get? x = some (dist + 1)) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ L ∨ (x ∈ ps ∧ M.get? x = none)) := by
  induction ps generalizing L M with
  | nil =>
    simp
  | cons p ps ih =>
    simp only [List.foldl_cons, bfsInnerStep]
    by_cases hC : M.contains p
    · simp only [hC, ↓reduceIte]
      have hSome : M.get? p ≠ none := by
        intro hN
        have := hm_contains_iff_isSome M p
        rw [hN] at this
        simp [hC] at this
      obtain ⟨h1, h2, h3, h4⟩ := ih L M
      refine ⟨h1, ?_, ?_, ?_⟩
      · intro x k hx
        rcases h2 x k hx with hM | ⟨hIn, hN, rfl⟩
        · exact Or.inl hM
        · exact Or.inr ⟨List.mem_cons_of_mem p hIn, hN, rfl⟩
      · intro x hx hN
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hN hSome
        · exact h3 x hx' hN
      · intro x
        rw [h4 x]
        constructor
        · rintro (hL | ⟨hIn, hN⟩)
          · exact Or.inl hL
          · exact Or.inr ⟨List.mem_cons_of_mem p hIn, hN⟩
        · rintro (hL | ⟨hIn, hN⟩)
          · exact Or.inl hL
          · rcases List.mem_cons.mp hIn with rfl | hIn'
            · exact absurd hN hSome
            · exact Or.inr ⟨hIn', hN⟩
    · simp only [hC, Bool.false_eq_true, ↓reduceIte]
      have hNone : M.get? p = none := by
        have := hm_contains_iff_isSome M p
        cases hG : M.get? p with
        | none => rfl
        | some v => rw [hG] at this; simp [hC] at this
      obtain ⟨h1, h2, h3, h4⟩ := ih (p :: L) (M.insert p (dist + 1))
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x k hx
        apply h1
        rw [hm_get?_insert]
        by_cases hEq : p == x
        · have : p = x := beq_iff_eq.mp hEq
          subst this; rw [hNone] at hx; cases hx
        · simp [hEq]; exact hx
      · intro x k hx
        rcases h2 x k hx with hIns | ⟨hIn, hN, rfl⟩
        · rw [hm_get?_insert] at hIns
          by_cases hEq : p == x
          · have : p = x := beq_iff_eq.mp hEq
            subst this
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hIns
            exact Or.inr ⟨List.mem_cons_self, hNone, hIns.symm⟩
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hIns
            exact Or.inl hIns
        · rw [hm_get?_insert] at hN
          by_cases hEq : p == x
          · simp [hEq] at hN
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hN
            exact Or.inr ⟨List.mem_cons_of_mem p hIn, hN, rfl⟩
      · intro x hx hN
        by_cases hEq : p = x
        · subst hEq
          exact h1 p (dist + 1) (by rw [hm_get?_insert]; simp)
        · apply h3 x
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd rfl hEq
            · exact hx'
          · rw [hm_get?_insert]
            have hBeq : (p == x) = false := beq_false_of_ne hEq
            simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
            exact hN
      · intro x
        rw [h4 x, List.mem_cons]
        constructor
        · rintro ((rfl | hL) | ⟨hIn, hN⟩)
          · exact Or.inr ⟨List.mem_cons_self, hNone⟩
          · exact Or.inl hL
          · rw [hm_get?_insert] at hN
            by_cases hEq : p == x
            · simp [hEq] at hN
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hN
              exact Or.inr ⟨List.mem_cons_of_mem p hIn, hN⟩
        · rintro (hL | ⟨hIn, hN⟩)
          · exact Or.inl (Or.inr hL)
          · rcases List.mem_cons.mp hIn with rfl | hIn'
            · exact Or.inl (Or.inl rfl)
            · by_cases hEq : p = x
              · subst hEq; exact Or.inl (Or.inl rfl)
              · refine Or.inr ⟨hIn', ?_⟩
                rw [hm_get?_insert]
                have hBeq : (p == x) = false := beq_false_of_ne hEq
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
                exact hN

private theorem bfsLayer_spec (revAdj : Std.HashMap Endpoint (List Endpoint)) (dist : Nat)
    (frontier : List Endpoint) (L : List Endpoint) (M : Std.HashMap Endpoint Nat) :
    let res := frontier.foldl (fun acc u => (revAdj.getD u []).foldl (bfsInnerStep dist) acc) (L, M)
    (∀ x k, M.get? x = some k → res.2.get? x = some k) ∧
    (∀ x k, res.2.get? x = some k →
      M.get? x = some k ∨ (M.get? x = none ∧ k = dist + 1 ∧ ∃ u ∈ frontier, x ∈ revAdj.getD u [])) ∧
    (∀ x, M.get? x = none → (∃ u ∈ frontier, x ∈ revAdj.getD u []) → res.2.get? x = some (dist + 1)) ∧
    (∀ x, x ∈ res.1 ↔ x ∈ L ∨ (M.get? x = none ∧ ∃ u ∈ frontier, x ∈ revAdj.getD u [])) := by
  induction frontier generalizing L M with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons]
    set mid := (revAdj.getD u []).foldl (bfsInnerStep dist) (L, M)
    obtain ⟨hM1, hM2, hM3, hM4⟩ := bfsInner_spec dist (revAdj.getD u []) L M
    obtain ⟨hI1, hI2, hI3, hI4⟩ := ih mid.1 mid.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x k hx; exact hI1 x k (hM1 x k hx)
    · intro x k hx
      rcases hI2 x k hx with hMid | ⟨hMidN, rfl, w, hw, hxw⟩
      · rcases hM2 x k hMid with hOrig | ⟨hxu, hOrigN, rfl⟩
        · exact Or.inl hOrig
        · exact Or.inr ⟨hOrigN, rfl, u, List.mem_cons_self, hxu⟩
      · have hOrigN : M.get? x = none := by
          cases hG : M.get? x with
          | none => rfl
          | some v => rw [hM1 x v hG] at hMidN; cases hMidN
        exact Or.inr ⟨hOrigN, rfl, w, List.mem_cons_of_mem u hw, hxw⟩
    · intro x hOrigN ⟨w, hw, hxw⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hI1 x (dist + 1) (hM3 x hxw hOrigN)
      · cases hMid : mid.2.get? x with
        | none => exact hI3 x hMid ⟨w, hw', hxw⟩
        | some v =>
          rcases hM2 x v hMid with hM | ⟨_, _, rfl⟩
          · rw [hOrigN] at hM; cases hM
          · exact hI1 x (dist + 1) hMid
    · intro x
      rw [hI4 x, hM4 x]
      constructor
      · rintro ((hL | ⟨hxu, hOrigN⟩) | ⟨hMidN, w, hw, hxw⟩)
        · exact Or.inl hL
        · exact Or.inr ⟨hOrigN, u, List.mem_cons_self, hxu⟩
        · have hOrigN : M.get? x = none := by
            cases hG : M.get? x with
            | none => rfl
            | some v => rw [hM1 x v hG] at hMidN; cases hMidN
          exact Or.inr ⟨hOrigN, w, List.mem_cons_of_mem u hw, hxw⟩
      · rintro (hL | ⟨hOrigN, w, hw, hxw⟩)
        · exact Or.inl (Or.inl hL)
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl (Or.inr ⟨hxw, hOrigN⟩)
          · cases hMid : mid.2.get? x with
            | none => exact Or.inr ⟨rfl, w, hw', hxw⟩
            | some v =>
              rcases hM2 x v hMid with hM | ⟨hxu, _, _⟩
              · rw [hOrigN] at hM; cases hM
              · exact Or.inl (Or.inr ⟨hxu, hOrigN⟩)

/-- Every vertex on a shortest path (except possibly the source) has an incoming edge in `revAdj`,
so every minimum hop distance is at most `revAdj.size`. -/
theorem minDist_le_revAdj_size {Edge : Endpoint → Endpoint → Prop}
    {revAdj : Std.HashMap Endpoint (List Endpoint)}
    (hRev : ∀ u v, u ∈ revAdj.getD v [] ↔ Edge u v)
    {x dest : Endpoint} {k : Nat} (hMin : MinDist Edge x dest k) :
    k ≤ revAdj.size := by
  -- Extract the `k` non-source vertices `v_1, ..., v_k` of a shortest path; each is a key of
  -- `revAdj` and has distinct minimum distance `k - i`, hence the list is `Nodup`.
  have hTail : ∀ (d : Nat) (y : Endpoint), MinDist Edge y dest d →
      ∃ vs : List Endpoint, vs.length = d ∧ vs.Nodup ∧
        (∀ v ∈ vs, v ∈ revAdj.keys) ∧ (∀ v ∈ vs, ∃ j < d, MinDist Edge v dest j) := by
    intro d
    induction d with
    | zero =>
      intro y _
      exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
    | succ d ih =>
      intro y hy
      obtain ⟨_, u, hu, hEdge⟩ := minDist_succ_iff.mp hy
      obtain ⟨vs, hLen, hNd, hKeys, hDist⟩ := ih u hu
      have huMem : u ∈ revAdj.keys := by
        rw [Std.HashMap.mem_keys]
        have hIn : y ∈ revAdj.getD u [] := (hRev y u).mpr hEdge
        rw [hm_getD_eq] at hIn
        cases hG : revAdj.get? u with
        | none => rw [hG] at hIn; simp at hIn
        | some _ => exact (hm_mem_iff_isSome_get? revAdj u).mpr (by rw [hG]; rfl)
      have huNotIn : u ∉ vs := by
        intro hMem
        obtain ⟨j, hjLt, hjMin⟩ := hDist u hMem
        have := minDist_unique hu hjMin
        omega
      refine ⟨u :: vs, by simp [hLen], List.nodup_cons.mpr ⟨huNotIn, hNd⟩, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact huMem
        · exact hKeys v hv'
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨d, Nat.lt_succ_self d, hu⟩
        · obtain ⟨j, hjLt, hjMin⟩ := hDist v hv'
          exact ⟨j, Nat.lt_trans hjLt (Nat.lt_succ_self d), hjMin⟩
  obtain ⟨vs, hLen, hNd, hKeys, _⟩ := hTail k x hMin
  have hLe := nodup_length_le_of_subset hNd hKeys
  rw [hLen, Std.HashMap.length_keys] at hLe
  exact hLe

private theorem bfs_inv_spec {Edge : Endpoint → Endpoint → Prop}
    {revAdj : Std.HashMap Endpoint (List Endpoint)} {dest : Endpoint}
    (hRev : ∀ u v, u ∈ revAdj.getD v [] ↔ Edge u v)
    (fuel dist : Nat) (frontier : List Endpoint) (seen : Std.HashMap Endpoint Nat)
    (hSeen : ∀ x k, seen.get? x = some k ↔ MinDist Edge x dest k ∧ k ≤ dist)
    (hFront : ∀ x, x ∈ frontier ↔ MinDist Edge x dest dist) :
    ∀ x k, (computeReverseDistances.bfs revAdj fuel frontier dist seen).get? x = some k ↔
      MinDist Edge x dest k ∧ k ≤ dist + fuel := by
  induction fuel generalizing dist frontier seen with
  | zero =>
    intro x k
    simp only [computeReverseDistances.bfs, Nat.add_zero]
    exact hSeen x k
  | succ fuel ih =>
    cases frontier with
    | nil =>
      intro x k
      simp only [computeReverseDistances.bfs]
      rw [hSeen x k]
      constructor
      · rintro ⟨hM, hLe⟩; exact ⟨hM, by omega⟩
      · rintro ⟨hM, _⟩
        refine ⟨hM, ?_⟩
        by_contra hGt
        obtain ⟨y, hy⟩ := minDist_tail_of_ge hM (by omega : dist ≤ k)
        have := (hFront y).mpr hy
        cases this
    | cons u us =>
      simp only [computeReverseDistances.bfs]
      set layer := (u :: us).foldl (fun acc v => (revAdj.getD v []).foldl (bfsInnerStep dist) acc) ([], seen)
      obtain ⟨hL1, hL2, hL3, hL4⟩ := bfsLayer_spec revAdj dist (u :: us) [] seen
      have hSeenNone : ∀ x, seen.get? x = none ↔ ¬ ∃ k ≤ dist, MinDist Edge x dest k := by
        intro x
        constructor
        · rintro hN ⟨k, hk, hMk⟩
          have := (hSeen x k).mpr ⟨hMk, hk⟩
          rw [hN] at this; cases this
        · intro hNo
          cases hG : seen.get? x with
          | none => rfl
          | some k =>
            obtain ⟨hMk, hk⟩ := (hSeen x k).mp hG
            exact absurd ⟨k, hk, hMk⟩ hNo
      have hPredEquiv : ∀ x, (seen.get? x = none ∧ ∃ v ∈ (u :: us), x ∈ revAdj.getD v []) ↔
          MinDist Edge x dest (dist + 1) := by
        intro x
        rw [minDist_succ_iff, hSeenNone]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨v, hv, hxv⟩; exact ⟨v, (hFront v).mp hv, (hRev x v).mp hxv⟩
        · rintro ⟨v, hv, hxv⟩; exact ⟨v, (hFront v).mpr hv, (hRev x v).mpr hxv⟩
      have hSeen' : ∀ x k, layer.2.get? x = some k ↔ MinDist Edge x dest k ∧ k ≤ dist + 1 := by
        intro x k
        constructor
        · intro hG
          rcases hL2 x k hG with hOld | ⟨hN, rfl, v, hv, hxv⟩
          · obtain ⟨hM, hLe⟩ := (hSeen x k).mp hOld
            exact ⟨hM, by omega⟩
          · exact ⟨(hPredEquiv x).mp ⟨hN, v, hv, hxv⟩, Nat.le_refl _⟩
        · rintro ⟨hM, hLe⟩
          by_cases hEq : k = dist + 1
          · subst hEq
            obtain ⟨hN, v, hv, hxv⟩ := (hPredEquiv x).mpr hM
            exact hL3 x hN ⟨v, hv, hxv⟩
          · exact hL1 x k ((hSeen x k).mpr ⟨hM, by omega⟩)
      have hFront' : ∀ x, x ∈ layer.1.reverse ↔ MinDist Edge x dest (dist + 1) := by
        intro x
        rw [List.mem_reverse, hL4 x]
        simp only [List.not_mem_nil, false_or]
        exact hPredEquiv x
      have hNext := ih (dist + 1) layer.1.reverse layer.2 hSeen' hFront'
      intro x k
      have hEq : dist + 1 + fuel = dist + (fuel + 1) := by omega
      rw [← hEq]
      exact hNext x k

/-- Exact shortest-hop characterization of `computeReverseDistances` on any reverse adjacency map. -/
theorem computeReverseDistances_exact {Edge : Endpoint → Endpoint → Prop}
    {revAdj : Std.HashMap Endpoint (List Endpoint)} {dest : Endpoint}
    (hRev : ∀ u v, u ∈ revAdj.getD v [] ↔ Edge u v) :
    ∀ x k, (computeReverseDistances revAdj dest).get? x = some k ↔ MinDist Edge x dest k := by
  unfold computeReverseDistances
  have hInitSeen : ∀ x k, (({} : Std.HashMap Endpoint Nat).insert dest 0).get? x = some k ↔
      MinDist Edge x dest k ∧ k ≤ 0 := by
    intro x k
    rw [hm_get?_insert]
    by_cases hEq : dest == x
    · have : dest = x := beq_iff_eq.mp hEq
      subst this
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨minDist_zero_iff.mpr rfl, Nat.le_refl 0⟩
      · rintro ⟨_, hk⟩; omega
    · have hNe : x ≠ dest := fun h => hEq (beq_iff_eq.mpr h.symm)
      simp only [hEq, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
        Std.HashMap.getElem?_empty, reduceCtorEq, false_iff]
      rintro ⟨hM, hk⟩
      have : k = 0 := by omega
      subst this
      exact hNe (minDist_zero_iff.mp hM)
  have hInitFront : ∀ x, x ∈ [dest] ↔ MinDist Edge x dest 0 := by
    intro x
    rw [List.mem_singleton, minDist_zero_iff]
  intro x k
  rw [bfs_inv_spec hRev (revAdj.size + 2) 0 [dest] _ hInitSeen hInitFront x k]
  constructor
  · exact And.left
  · intro hM
    have hLe := minDist_le_revAdj_size hRev hM
    exact ⟨hM, by omega⟩

theorem computeReverseDistances_none_iff {Edge : Endpoint → Endpoint → Prop}
    {revAdj : Std.HashMap Endpoint (List Endpoint)} {dest : Endpoint}
    (hRev : ∀ u v, u ∈ revAdj.getD v [] ↔ Edge u v) (x : Endpoint) :
    (computeReverseDistances revAdj dest).get? x = none ↔ ∀ d, ¬ Reach Edge x dest d := by
  constructor
  · intro hN d hd
    obtain ⟨d', _, hd'⟩ := minDist_exists_of_reach hd
    have := (computeReverseDistances_exact hRev x d').mpr hd'
    rw [hN] at this; cases this
  · intro hNo
    cases hG : (computeReverseDistances revAdj dest).get? x with
    | none => rfl
    | some k =>
      have hM := (computeReverseDistances_exact hRev x k).mp hG
      exact absurd hM.1 (hNo k)

/-! ## 3. `shortestNextSwitches`, `pickCandidate`, and `materializeHops` -/

theorem shortestNextSwitches_eq {Edge : Endpoint → Endpoint → Prop}
    {fabric : VerifiedFabric} {distMap : Std.HashMap Endpoint Nat} {dest : Endpoint}
    {curSw dCur : Nat} {descending : Bool} {expected : List Nat}
    (hFwd : ∀ v, v ∈ fabric.fwdAdj.getD (.switch curSw) [] ↔ Edge (.switch curSw) v)
    (hNodup : (fabric.fwdAdj.getD (.switch curSw) []).Nodup)
    (hDist : ∀ x k, distMap.get? x = some k ↔ MinDist Edge x dest k)
    (hCur : MinDist Edge (.switch curSw) dest (dCur + 1))
    (hMem : ∀ w, w ∈ expected ↔ Edge (.switch curSw) (.switch w) ∧ MinDist Edge (.switch w) dest dCur)
    (hSorted : expected.Pairwise (if descending then (· > ·) else (· < ·)))
    (hNonempty : expected ≠ []) :
    shortestNextSwitches fabric distMap curSw descending = .ok expected.toArray := by
  unfold shortestNextSwitches
  have hCurG : distMap.get? (.switch curSw) = some (dCur + 1) := (hDist _ _).mpr hCur
  simp only [hCurG, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  -- Fold over `fabric.fwdAdj.getD (.switch curSw) []` collects matching switch neighbors.
  have hFold : ∀ (xs : List Endpoint) (acc : Array Nat),
      (forIn xs acc (fun next cands =>
        match next with
        | .switch nextSw =>
          if (distMap.get? next == some dCur) = true then pure (.yield (cands.push nextSw))
          else pure (.yield cands)
        | _ => pure (.yield cands)) : Except String (Array Nat)) =
      .ok (acc ++ (xs.filterMap fun
        | .switch nextSw => if distMap.get? (.switch nextSw) == some dCur then some nextSw else none
        | .host _ => none).toArray) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.forIn_cons]
      cases x with
      | host h =>
        simp only [pure_bind, List.filterMap_cons]
        exact ih acc
      | switch sw =>
        by_cases hEq : (distMap.get? (.switch sw) == some dCur) = true
        · simp only [hEq, ↓reduceIte, pure_bind, List.filterMap_cons]
          rw [ih (acc.push sw)]
          congr 1
          apply Array.toList_inj.mp
          simp
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, pure_bind, List.filterMap_cons]
          exact ih acc
  change ((forIn (fabric.fwdAdj.getD (.switch curSw) []) #[] (fun next cands =>
        match next with
        | .switch nextSw =>
          if (distMap.get? next == some dCur) = true then pure (.yield (cands.push nextSw))
          else pure (.yield cands)
        | _ => pure (.yield cands)) : Except String (Array Nat)) >>= _) = _
  rw [hFold]
  simp only [Array.empty_append, bind, Except.bind, List.toList_toArray]
  set raw := (fabric.fwdAdj.getD (.switch curSw) []).filterMap fun
    | .switch nextSw => if distMap.get? (.switch nextSw) == some dCur then some nextSw else none
    | .host _ => none
  have hRawMem : ∀ w, w ∈ raw ↔ w ∈ expected := by
    intro w
    rw [hMem w]
    simp only [raw, List.mem_filterMap]
    constructor
    · rintro ⟨ep, hEp, hSome⟩
      cases ep with
      | host _ => simp at hSome
      | switch sw =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hSome
        obtain ⟨hD, rfl⟩ := hSome
        exact ⟨(hFwd _).mp hEp, (hDist _ _).mp (beq_iff_eq.mp hD)⟩
    · rintro ⟨hE, hD⟩
      refine ⟨.switch w, (hFwd _).mpr hE, ?_⟩
      dsimp only
      rw [(hDist _ _).mpr hD]
      simp
  have hRawNodup : raw.Nodup := by
    have : ∀ (xs : List Endpoint), xs.Nodup →
        (xs.filterMap fun
          | .switch nextSw => if distMap.get? (.switch nextSw) == some dCur then some nextSw else none
          | .host _ => none).Nodup := by
      intro xs hNd
      induction xs with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        obtain ⟨hNotIn, hNd'⟩ := List.nodup_cons.mp hNd
        cases x with
        | host _ => exact ih hNd'
        | switch sw =>
          by_cases hD : (distMap.get? (.switch sw) == some dCur) = true
          · simp only [List.filterMap_cons, hD, ↓reduceIte]
            refine List.nodup_cons.mpr ⟨?_, ih hNd'⟩
            intro hIn
            obtain ⟨ep, hEp, hSome⟩ := List.mem_filterMap.mp hIn
            cases ep with
            | host _ => simp at hSome
            | switch sw' =>
              simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hSome
              obtain ⟨_, rfl⟩ := hSome
              exact hNotIn hEp
          · simp only [List.filterMap_cons, hD, Bool.false_eq_true, ↓reduceIte]
            exact ih hNd'
    exact this _ hNodup
  have hExpNodup : expected.Nodup := by
    cases descending
    · exact hSorted.imp fun h => Nat.ne_of_lt h
    · exact hSorted.imp fun h => Nat.ne_of_gt h
  have hPerm : raw.Perm expected := (List.perm_ext_iff_of_nodup hRawNodup hExpNodup).mpr hRawMem
  have hMerge : raw.mergeSort (fun a b => if descending then decide (a ≥ b) else decide (a ≤ b)) = expected := by
    cases descending
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSorted ⊢
      exact mergeSort_eq_of_perm_pairwise
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
        (by simp only [decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _)
        (by simp only [decide_eq_true_eq]; exact fun _ _ => Nat.le_antisymm)
        (by simp only [decide_eq_true_eq]; exact fun _ _ => Nat.le_of_lt)
        raw expected hPerm hSorted
    · simp only [↓reduceIte] at hSorted ⊢
      exact mergeSort_eq_of_perm_pairwise
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ h1 h2 => Nat.le_trans h2 h1)
        (by simp only [decide_eq_true_eq]; exact fun a b => by omega)
        (by simp only [decide_eq_true_eq]; exact fun _ _ h1 h2 => Nat.le_antisymm h2 h1)
        (by simp only [decide_eq_true_eq]; exact fun _ _ h => Nat.le_of_lt h)
        raw expected hPerm hSorted
  rw [hMerge]
  have hNotEmpty : expected.toArray.isEmpty = false := by
    cases expected with
    | nil => exact absurd rfl hNonempty
    | cons _ _ => rfl
  simp [hNotEmpty]

theorem pickCandidate_eq (cands : Array Nat) (index : Nat) (label : String)
    (hLt : index < cands.size) :
    pickCandidate cands index label = .ok cands[index] := by
  simp [pickCandidate, hLt]

/-- Convert a `RailSpec.Node` to LeanGuard's `Endpoint`. -/
def endpointOf : RailSpec.Node → Endpoint
  | .host id => .host id
  | .switch id => .switch id

/-- Consecutive endpoint pairs along `[H:src, S:s0, ..., S:sk, H:dst]`. -/
def hopPairsOf (src dst : Nat) (switches : List Nat) : List (Endpoint × Endpoint) :=
  materializeHops.pairs ([.host src] ++ switches.map Endpoint.switch ++ [.host dst])

private theorem pairs_switch_hops (s : Nat) (rest : List Nat) (dst : Nat) :
    materializeHops.pairs ((Endpoint.switch s :: rest.map Endpoint.switch) ++ [.host dst]) =
      (RailSpec.hops (s :: rest)).map (fun p => (endpointOf p.1, endpointOf p.2)) ++
        [(.switch ((s :: rest).getLast (List.cons_ne_nil _ _)), .host dst)] := by
  induction rest generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.cons_append, materializeHops.pairs, RailSpec.hops, endpointOf,
      List.getLast_cons (List.cons_ne_nil t ts)]
    exact congrArg ((.switch s, .switch t) :: ·) (ih t)

/-- On any nonempty switch sequence, `materializeHops`'s endpoint pairs equal `RailSpec.links`. -/
theorem hopPairsOf_eq_links (src dst : Nat) (switches : List Nat) (hNe : switches ≠ []) :
    hopPairsOf src dst switches =
      (RailSpec.links src dst switches).map (fun p => (endpointOf p.1, endpointOf p.2)) := by
  cases switches with
  | nil => exact absurd rfl hNe
  | cons s rest =>
    simp only [hopPairsOf, List.cons_append, List.nil_append, List.map_cons, materializeHops.pairs,
      RailSpec.links, List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil s rest),
      List.map_cons, List.map_append, endpointOf]
    exact congrArg ((.host src, .switch s) :: ·) (pairs_switch_hops s rest dst)

/-- Materializing hops from link declarations. -/
def expectedHopsOf (links : List LinkDecl) (dstLp : Nat) : List ExpectedHop :=
  (List.range links.length).map fun i =>
    let cur := links[i]!
    let nextLp := if i + 1 < links.length then links[i + 1]!.sendingLp else dstLp
    { linkId := cur.linkId, senderLp := cur.sendingLp, remoteTargetLp := nextLp }

theorem materializeHops_iff (fabric : VerifiedFabric) (srcHost dstHost : Nat) (switches : List Nat)
    (hops : Array ExpectedHop) :
    materializeHops fabric srcHost dstHost switches = .ok hops ↔
      ∃ (links : List LinkDecl) (dstLp : Nat),
        (hopPairsOf srcHost dstHost switches).mapM fabric.linkByEndpoints.get? = some links ∧
        fabric.hostLp.get? dstHost = some dstLp ∧
        hops.toList = expectedHopsOf links dstLp := by
  -- First loop: look up each `(u, v)` in `hopPairsOf` (parameterized over any step function).
  have hLook : ∀ (step : (Endpoint × Endpoint) → Array LinkDecl → Except String (ForInStep (Array LinkDecl)))
      (_hSome : ∀ uv ls l, fabric.linkByEndpoints.get? uv = some l → step uv ls = pure (.yield (ls.push l)))
      (_hNone : ∀ uv ls, fabric.linkByEndpoints.get? uv = none → ∃ e, step uv ls = .error e)
      (ps : List (Endpoint × Endpoint)) (acc out : Array LinkDecl),
      (forIn ps acc step : Except String (Array LinkDecl)) = .ok out ↔
      ∃ ls : List LinkDecl, ps.mapM fabric.linkByEndpoints.get? = some ls ∧
        out.toList = acc.toList ++ ls := by
    intro step hSome hNone ps
    induction ps with
    | nil =>
      intro acc out
      simp only [List.forIn_nil, except_pure_ctor, Except.ok.injEq, List.mapM_nil, pure,
        Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨[], rfl, by simp⟩
      · rintro ⟨_, rfl, hEq⟩
        exact (Array.toList_inj.mp (by simpa using hEq)).symm
    | cons uv rest ih =>
      intro acc out
      rw [List.forIn_cons]
      cases hG : fabric.linkByEndpoints.get? uv with
      | none =>
        obtain ⟨e, he⟩ := hNone uv acc hG
        rw [he]
        simp only [bind, Except.bind, List.mapM_cons, hG, reduceCtorEq, false_iff, not_exists,
          not_and]
        intro ls hMap
        cases hMap
      | some l =>
        rw [hSome uv acc l hG]
        simp only [pure_bind, List.mapM_cons, hG]
        rw [ih (acc.push l) out]
        constructor
        · rintro ⟨ls, hM, hEq⟩
          refine ⟨l :: ls, by rw [hM]; rfl, ?_⟩
          simpa using hEq
        · rintro ⟨ls, hM, hEq⟩
          cases hR : rest.mapM fabric.linkByEndpoints.get? with
          | none => rw [hR] at hM; cases hM
          | some rs =>
            rw [hR] at hM
            simp only [bind, Option.bind, pure, Option.some.injEq] at hM
            subst hM
            exact ⟨rs, rfl, by simpa using hEq⟩
  -- Second loop: build `ExpectedHop` entries from `links`.
  have hBuild : ∀ (links : Array LinkDecl) (dstLp : Nat) (is : List Nat) (acc : Array ExpectedHop),
      (∀ i ∈ is, i < links.size) →
      (forIn is acc (fun i hs =>
        if hcur : i < links.size then
          let cur := links[i]
          let nextLp := if hnext : i + 1 < links.size then links[i + 1].sendingLp else dstLp
          pure (.yield (hs.push { linkId := cur.linkId, senderLp := cur.sendingLp, remoteTargetLp := nextLp }))
        else pure (.yield hs)) : Except String (Array ExpectedHop)) =
      .ok (acc ++ (is.map fun i =>
        let cur := links.toList[i]!
        let nextLp := if i + 1 < links.toList.length then links.toList[i + 1]!.sendingLp else dstLp
        { linkId := cur.linkId, senderLp := cur.sendingLp, remoteTargetLp := nextLp }).toArray) := by
    intro links dstLp is
    induction is with
    | nil => intro acc _; simp
    | cons i is ih =>
      intro acc hB
      have hi : i < links.size := hB i List.mem_cons_self
      rw [List.forIn_cons]
      simp only [hi, ↓reduceDIte, pure_bind]
      rw [ih _ (fun j hj => hB j (List.mem_cons_of_mem i hj))]
      congr 1
      apply Array.toList_inj.mp
      have hCur : links[i] = links.toList[i]! := by
        rw [← Array.getElem_toList, getElem!_pos links.toList i (by simpa using hi)]
      have hNext : (if hnext : i + 1 < links.size then links[i + 1].sendingLp else dstLp) =
          (if i + 1 < links.toList.length then links.toList[i + 1]!.sendingLp else dstLp) := by
        by_cases hn : i + 1 < links.size
        · simp only [hn, ↓reduceDIte, Array.length_toList, ↓reduceIte]
          rw [← Array.getElem_toList, getElem!_pos links.toList (i + 1) (by simpa using hn)]
        · simp only [hn, ↓reduceDIte, Array.length_toList, ↓reduceIte]
      simp [hCur, hNext]
  unfold materializeHops
  dsimp only
  rw [bind_ok_iff]
  have hLookM := hLook
    (fun x __s =>
      match fabric.linkByEndpoints.get? (x.1, x.2) with
      | some l => pure (.yield (__s.push l))
      | _ => do
        throw s!"expected route hop {x.1.label} -> {x.2.label} missing from verified fabric"
        pure (.yield __s))
    (fun uv ls l hG => by rcases uv with ⟨u, v⟩; dsimp only; rw [hG])
    (fun uv ls hG => by rcases uv with ⟨u, v⟩; dsimp only; rw [hG]; exact ⟨_, rfl⟩)
    (hopPairsOf srcHost dstHost switches) #[]
  constructor
  · rintro ⟨linksArr, hL, hRest⟩
    obtain ⟨links, hF, hArrEq⟩ := (hLookM linksArr).mp hL
    simp only [List.nil_append] at hArrEq
    cases hDst : fabric.hostLp.get? dstHost with
    | none =>
      simp only [hDst, throw, throwThe, MonadExceptOf.throw] at hRest
      cases hRest
    | some dstLp =>
      simp only [hDst] at hRest
      rw [hBuild linksArr dstLp (List.range linksArr.size) #[] (fun i hi => List.mem_range.mp hi)] at hRest
      simp only [Array.empty_append, bind, Except.bind, except_pure, Except.ok.injEq] at hRest
      subst hRest
      refine ⟨links, dstLp, hF, rfl, ?_⟩
      simp [expectedHopsOf, hArrEq, Array.size_eq_length_toList]
  · rintro ⟨links, dstLp, hF, hDst, hHops⟩
    refine ⟨links.toArray, (hLookM links.toArray).mpr ⟨links, hF, by simp⟩, ?_⟩
    simp only [hDst]
    rw [hBuild links.toArray dstLp (List.range links.toArray.size) #[] (fun i hi => List.mem_range.mp hi)]
    simp only [Array.empty_append, bind, Except.bind, except_pure, Except.ok.injEq]
    apply Array.toList_inj.mp
    simpa [expectedHopsOf] using hHops.symm

/-! ## 4. `verifyFabric` host and link map characterization -/

/-- Exact graph semantics of a verified fabric for a given expected directed-edge predicate. -/
structure FabricModel (m : Manifest) (Edge : Endpoint → Endpoint → Prop) (f : VerifiedFabric) : Prop where
  hosts_nodup : (m.hosts.map (·.hostId)).Nodup
  hostLp_nodup : (m.hosts.map (·.hostLp)).Nodup
  links_nodup : (m.links.map fun l => (l.src, l.dst)).Nodup
  hostAttach_iff : ∀ hid sw, f.hostAttach.get? hid = some sw ↔
    ∃ h ∈ m.hosts, h.hostId = hid ∧ h.switchId = sw
  hostLp_iff : ∀ hid hlp, f.hostLp.get? hid = some hlp ↔
    ∃ h ∈ m.hosts, h.hostId = hid ∧ h.hostLp = hlp
  linkByEndpoints_mem : ∀ uv, uv ∈ f.linkByEndpoints ↔ Edge uv.1 uv.2
  linkByEndpoints_spec : ∀ uv l, f.linkByEndpoints.get? uv = some l →
    l ∈ m.links ∧ l.src = uv.1 ∧ l.dst = uv.2 ∧ f.linkById.get? l.linkId = some l ∧
    f.lpOwner.get? l.sendingLp = some l.src ∧
    (∀ hid, l.src = .host hid → f.hostLp.get? hid = some l.sendingLp) ∧
    (∀ sw, l.src = .switch sw → f.switchLpEgress.get? l.sendingLp = some l)
  fwdAdj_iff : ∀ u v, v ∈ f.fwdAdj.getD u [] ↔ Edge u v
  fwdAdj_nodup : ∀ u, (f.fwdAdj.getD u []).Nodup
  revAdj_iff : ∀ u v, u ∈ f.revAdj.getD v [] ↔ Edge u v
  revAdj_nodup : ∀ v, (f.revAdj.getD v []).Nodup

/-- Host-phase loop accumulator of `verifyFabric`. -/
abbrev HostAcc := Std.HashMap Nat Nat × Std.HashMap Nat Nat × Std.HashMap Nat Endpoint ×
  Std.HashSet (Endpoint × Endpoint)

def verifyHostStep (h : HostDecl) (acc : HostAcc) : Except String (ForInStep HostAcc) := do
  let (hostAttach, hostLp, lpOwner, expectedEdges) := acc
  LeanGuard.Shared.require h.line (!hostAttach.contains h.hostId) s!"duplicate host declaration {h.hostId}"
  LeanGuard.Shared.require h.line (!lpOwner.contains h.hostLp) s!"duplicate LP id {h.hostLp}"
  let hostAttach := hostAttach.insert h.hostId h.switchId
  let hostLp := hostLp.insert h.hostId h.hostLp
  let lpOwner := lpOwner.insert h.hostLp (.host h.hostId)
  let expectedEdges := expectedEdges.insert (.host h.hostId, .switch h.switchId)
  let expectedEdges := expectedEdges.insert (.switch h.switchId, .host h.hostId)
  pure (.yield (hostAttach, hostLp, lpOwner, expectedEdges))

theorem verifyHostLoop_spec (hs : List HostDecl) (acc : HostAcc)
    (hSync : ∀ hid, acc.1.contains hid = acc.2.1.contains hid) :
    (∀ out, (forIn hs acc verifyHostStep : Except String HostAcc) = .ok out →
      (hs.map (·.hostId)).Nodup ∧ (hs.map (·.hostLp)).Nodup ∧
      (∀ h ∈ hs, !acc.1.contains h.hostId ∧ !acc.2.2.1.contains h.hostLp) ∧
      (∀ hid sw, out.1.get? hid = some sw ↔
        acc.1.get? hid = some sw ∨ ∃ h ∈ hs, h.hostId = hid ∧ h.switchId = sw) ∧
      (∀ hid hlp, out.2.1.get? hid = some hlp ↔
        acc.2.1.get? hid = some hlp ∨ ∃ h ∈ hs, h.hostId = hid ∧ h.hostLp = hlp) ∧
      (∀ lp ep, out.2.2.1.get? lp = some ep ↔
        acc.2.2.1.get? lp = some ep ∨ ∃ h ∈ hs, h.hostLp = lp ∧ ep = .host h.hostId) ∧
      (∀ e, e ∈ out.2.2.2 ↔ e ∈ acc.2.2.2 ∨
        ∃ h ∈ hs, e = (.host h.hostId, .switch h.switchId) ∨
          e = (.switch h.switchId, .host h.hostId))) ∧
    ((hs.map (·.hostId)).Nodup → (hs.map (·.hostLp)).Nodup →
      (∀ h ∈ hs, !acc.1.contains h.hostId ∧ !acc.2.2.1.contains h.hostLp) →
      ∃ out, (forIn hs acc verifyHostStep : Except String HostAcc) = .ok out) := by
  induction hs generalizing acc with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro out hOk
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hOk
      subst hOk
      exact ⟨List.nodup_nil, List.nodup_nil, by simp, by simp, by simp, by simp, by simp⟩
    · intro _ _ _
      exact ⟨acc, rfl⟩
  | cons h hs ih =>
    rcases acc with ⟨ha, hl, lo, ee⟩
    have hNextSync : ∀ hid, (ha.insert h.hostId h.switchId).contains hid =
        (hl.insert h.hostId h.hostLp).contains hid := by
      intro hid
      simp [Std.HashMap.contains_insert, hSync hid]
    obtain ⟨hFwd, hBwd⟩ := ih (ha.insert h.hostId h.switchId, hl.insert h.hostId h.hostLp,
      lo.insert h.hostLp (.host h.hostId),
      (ee.insert (.host h.hostId, .switch h.switchId)).insert (.switch h.switchId, .host h.hostId)) hNextSync
    constructor
    · intro out hOk
      rw [List.forIn_cons] at hOk
      simp only [verifyHostStep, bind_assoc, require_bind_ok_iff, pure_bind] at hOk
      obtain ⟨hNotHa, hNotLo, hRest⟩ := hOk
      obtain ⟨hNdId, hNdLp, hDisj, hHa, hHl, hLo, hEe⟩ := hFwd out hRest
      have hIdNotIn : h.hostId ∉ hs.map (·.hostId) := by
        intro hMem
        obtain ⟨h', hh', hEq⟩ := List.mem_map.mp hMem
        have hC := (hDisj h' hh').1
        simp [Std.HashMap.contains_insert, hEq] at hC
      have hLpNotIn : h.hostLp ∉ hs.map (·.hostLp) := by
        intro hMem
        obtain ⟨h', hh', hEq⟩ := List.mem_map.mp hMem
        have hC := (hDisj h' hh').2
        simp [Std.HashMap.contains_insert, hEq] at hC
      have hHaNone : ha.get? h.hostId = none := by
        have := hm_contains_iff_isSome ha h.hostId
        cases hG : ha.get? h.hostId with
        | none => rfl
        | some _ => rw [hG] at this; simp at hNotHa; simp [hNotHa] at this
      have hHlNone : hl.get? h.hostId = none := by
        have hNotHl : hl.contains h.hostId = false := by
          rw [← hSync h.hostId]; simpa using hNotHa
        have := hm_contains_iff_isSome hl h.hostId
        cases hG : hl.get? h.hostId with
        | none => rfl
        | some _ => rw [hG] at this; simp [hNotHl] at this
      have hLoNone : lo.get? h.hostLp = none := by
        have := hm_contains_iff_isSome lo h.hostLp
        cases hG : lo.get? h.hostLp with
        | none => rfl
        | some _ => rw [hG] at this; simp at hNotLo; simp [hNotLo] at this
      refine ⟨List.nodup_cons.mpr ⟨hIdNotIn, hNdId⟩, List.nodup_cons.mpr ⟨hLpNotIn, hNdLp⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h' hh'
        rcases List.mem_cons.mp hh' with rfl | hh''
        · exact ⟨hNotHa, hNotLo⟩
        · have ⟨h1, h2⟩ := hDisj h' hh''
          simp only [Std.HashMap.contains_insert, Bool.not_eq_true', Bool.or_eq_false_iff] at h1 h2
          exact ⟨by simp [h1.2], by simp [h2.2]⟩
      · intro hid sw
        rw [hHa hid sw, hm_get?_insert]
        by_cases hEq : h.hostId == hid
        · have hEq' : h.hostId = hid := beq_iff_eq.mp hEq
          subst hEq'
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hHaNone, reduceCtorEq, false_or]
          constructor
          · rintro (rfl | ⟨h', hh', hId', hSw'⟩)
            · exact ⟨h, List.mem_cons_self, rfl, rfl⟩
            · exact ⟨h', List.mem_cons_of_mem h hh', hId', hSw'⟩
          · rintro ⟨h', hh', hId', hSw'⟩
            rcases List.mem_cons.mp hh' with rfl | hh''
            · exact Or.inl hSw'
            · exact Or.inr ⟨h', hh'', hId', hSw'⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (hOld | ⟨h', hh', hId', hSw'⟩)
            · exact Or.inl hOld
            · exact Or.inr ⟨h', List.mem_cons_of_mem h hh', hId', hSw'⟩
          · rintro (hOld | ⟨h', hh', hId', hSw'⟩)
            · exact Or.inl hOld
            · rcases List.mem_cons.mp hh' with rfl | hh''
              · exact absurd (beq_iff_eq.mpr hId') hEq
              · exact Or.inr ⟨h', hh'', hId', hSw'⟩
      · intro hid hlp
        rw [hHl hid hlp, hm_get?_insert]
        by_cases hEq : h.hostId == hid
        · have hEq' : h.hostId = hid := beq_iff_eq.mp hEq
          subst hEq'
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hHlNone, reduceCtorEq, false_or]
          constructor
          · rintro (rfl | ⟨h', hh', hId', hLp'⟩)
            · exact ⟨h, List.mem_cons_self, rfl, rfl⟩
            · exact ⟨h', List.mem_cons_of_mem h hh', hId', hLp'⟩
          · rintro ⟨h', hh', hId', hLp'⟩
            rcases List.mem_cons.mp hh' with rfl | hh''
            · exact Or.inl hLp'
            · exact Or.inr ⟨h', hh'', hId', hLp'⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (hOld | ⟨h', hh', hId', hLp'⟩)
            · exact Or.inl hOld
            · exact Or.inr ⟨h', List.mem_cons_of_mem h hh', hId', hLp'⟩
          · rintro (hOld | ⟨h', hh', hId', hLp'⟩)
            · exact Or.inl hOld
            · rcases List.mem_cons.mp hh' with rfl | hh''
              · exact absurd (beq_iff_eq.mpr hId') hEq
              · exact Or.inr ⟨h', hh'', hId', hLp'⟩
      · intro lp ep
        rw [hLo lp ep, hm_get?_insert]
        by_cases hEq : h.hostLp == lp
        · have hEq' : h.hostLp = lp := beq_iff_eq.mp hEq
          subst hEq'
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, hLoNone, reduceCtorEq, false_or]
          constructor
          · rintro (rfl | ⟨h', hh', hLp', hEp'⟩)
            · exact ⟨h, List.mem_cons_self, rfl, rfl⟩
            · exact ⟨h', List.mem_cons_of_mem h hh', hLp', hEp'⟩
          · rintro ⟨h', hh', hLp', hEp'⟩
            rcases List.mem_cons.mp hh' with rfl | hh''
            · exact Or.inl hEp'.symm
            · exact Or.inr ⟨h', hh'', hLp', hEp'⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (hOld | ⟨h', hh', hLp', hEp'⟩)
            · exact Or.inl hOld
            · exact Or.inr ⟨h', List.mem_cons_of_mem h hh', hLp', hEp'⟩
          · rintro (hOld | ⟨h', hh', hLp', hEp'⟩)
            · exact Or.inl hOld
            · rcases List.mem_cons.mp hh' with rfl | hh''
              · exact absurd (beq_iff_eq.mpr hLp') hEq
              · exact Or.inr ⟨h', hh'', hLp', hEp'⟩
      · intro e
        rw [hEe e, Std.HashSet.mem_insert, Std.HashSet.mem_insert]
        simp only [beq_iff_eq, List.mem_cons]
        constructor
        · rintro ((rfl | rfl | hOld) | ⟨h', hh', hEq⟩)
          · exact Or.inr ⟨h, Or.inl rfl, Or.inr rfl⟩
          · exact Or.inr ⟨h, Or.inl rfl, Or.inl rfl⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨h', Or.inr hh', hEq⟩
        · rintro (hOld | ⟨h', rfl | hh', hEq⟩)
          · exact Or.inl (Or.inr (Or.inr hOld))
          · rcases hEq with rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h', hh', hEq⟩
    · intro hNdId hNdLp hDisj
      obtain ⟨hIdNotIn, hNdId'⟩ := List.nodup_cons.mp hNdId
      obtain ⟨hLpNotIn, hNdLp'⟩ := List.nodup_cons.mp hNdLp
      have ⟨hH1, hH2⟩ := hDisj h List.mem_cons_self
      rw [List.forIn_cons]
      simp only [verifyHostStep, LeanGuard.Shared.require, hH1, hH2, ↓reduceIte, pure_bind]
      apply hBwd hNdId' hNdLp'
      intro h' hh'
      have ⟨h1, h2⟩ := hDisj h' (List.mem_cons_of_mem h hh')
      have hNeId : h.hostId ≠ h'.hostId := fun heq => hIdNotIn (List.mem_map.mpr ⟨h', hh', heq.symm⟩)
      have hNeLp : h.hostLp ≠ h'.hostLp := fun heq => hLpNotIn (List.mem_map.mpr ⟨h', hh', heq.symm⟩)
      simp only [Std.HashMap.contains_insert, beq_false_of_ne hNeId, beq_false_of_ne hNeLp,
        Bool.false_or]
      exact ⟨h1, h2⟩

/-- Link-phase loop accumulator of `verifyFabric`: `(lpOwner, linkById, linkByEndpoints,
switchLpEgress, fwdAdj, revAdj)`, matching `verifyFabric`'s `do`-elaborated mutable state order. -/
abbrev LinkAcc := Std.HashMap Nat Endpoint × Std.HashMap Nat LinkDecl ×
  Std.HashMap (Endpoint × Endpoint) LinkDecl × Std.HashMap Nat LinkDecl ×
  Std.HashMap Endpoint (List Endpoint) × Std.HashMap Endpoint (List Endpoint)

def verifyLinkStep (hostLp : Std.HashMap Nat Nat)
    (expectedEdges : Std.HashSet (Endpoint × Endpoint))
    (l : LinkDecl) (acc : LinkAcc) : Except String (ForInStep LinkAcc) := do
  let (lpOwner, linkById, linkByEndpoints, switchLpEgress, fwdAdj, revAdj) := acc
  LeanGuard.Shared.require l.line (!linkById.contains l.linkId) s!"duplicate link_id {l.linkId}"
  LeanGuard.Shared.require l.line (!linkByEndpoints.contains (l.src, l.dst))
    s!"duplicate directed link {l.src.label} -> {l.dst.label}"
  LeanGuard.Shared.require l.line (expectedEdges.contains (l.src, l.dst))
    s!"link {l.linkId} ({l.src.label} -> {l.dst.label}) does not belong to declared fabric"
  let (lpOwner, switchLpEgress) ← match l.src with
    | .host h =>
      let some hlp := hostLp.get? h
        | throw s!"manifest line {l.line}: link {l.linkId} references undeclared host {h}"
      LeanGuard.Shared.require l.line (l.sendingLp = hlp)
        s!"host link {l.linkId} sending_lp {l.sendingLp} != host_lp {hlp}"
      pure (lpOwner, switchLpEgress)
    | .switch _ =>
      LeanGuard.Shared.require l.line (!lpOwner.contains l.sendingLp)
        s!"switch link {l.linkId} reuses sending_lp {l.sendingLp}"
      pure (lpOwner.insert l.sendingLp l.src, switchLpEgress.insert l.sendingLp l)
  let linkById := linkById.insert l.linkId l
  let linkByEndpoints := linkByEndpoints.insert (l.src, l.dst) l
  let fwdAdj := fwdAdj.insert l.src (l.dst :: fwdAdj.getD l.src [])
  let revAdj := revAdj.insert l.dst (l.src :: revAdj.getD l.dst [])
  pure (.yield (lpOwner, linkById, linkByEndpoints, switchLpEgress, fwdAdj, revAdj))

private theorem hashMap_size_eq_hashSet_size_subset {α β : Type} [BEq α] [Hashable α]
    [LawfulHashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (s : Std.HashSet α)
    (hSub : ∀ k, k ∈ m → k ∈ s) (hSize : m.size = s.size) :
    ∀ k, k ∈ m ↔ k ∈ s := by
  intro k
  constructor
  · exact hSub k
  · intro hk
    by_contra hNot
    have hSub2 : m.keys ⊆ s.toList.erase k := by
      intro x hx
      have hxS : x ∈ s.toList := Std.HashSet.mem_toList.mpr (hSub x (Std.HashMap.mem_keys.mp hx))
      have hNe : x ≠ k := fun h => hNot (h ▸ Std.HashMap.mem_keys.mp hx)
      exact (List.mem_erase_of_ne hNe).mpr hxS
    have hLe := nodup_length_le_of_subset (hm_keys_nodup m) hSub2
    have hEraseLen : (s.toList.erase k).length = s.toList.length - 1 :=
      List.length_erase_of_mem (Std.HashSet.mem_toList.mpr hk)
    have hPos : 0 < s.toList.length := List.length_pos_of_mem (Std.HashSet.mem_toList.mpr hk)
    rw [Std.HashMap.length_keys, hEraseLen, Std.HashSet.length_toList] at hLe
    rw [Std.HashSet.length_toList] at hPos
    omega

/-- Invariant propagated through the link-verification loop of `verifyFabric`. -/
structure LinkLoopInv (hostLp : Std.HashMap Nat Nat)
    (expectedEdges : Std.HashSet (Endpoint × Endpoint))
    (linksAll : List LinkDecl) (acc : LinkAcc) : Prop where
  byId_sub : ∀ id l, acc.2.1.get? id = some l → l ∈ linksAll ∧ l.linkId = id
  byEp_sub : ∀ uv, uv ∈ acc.2.2.1 → uv ∈ expectedEdges
  byEp_spec : ∀ uv l, acc.2.2.1.get? uv = some l →
    l ∈ linksAll ∧ l.src = uv.1 ∧ l.dst = uv.2 ∧ acc.2.1.get? l.linkId = some l ∧
    acc.1.get? l.sendingLp = some l.src ∧
    (∀ hid, l.src = .host hid → hostLp.get? hid = some l.sendingLp) ∧
    (∀ sw, l.src = .switch sw → acc.2.2.2.1.get? l.sendingLp = some l)
  fwd_iff : ∀ u v, v ∈ acc.2.2.2.2.1.getD u [] ↔ (u, v) ∈ acc.2.2.1
  fwd_nodup : ∀ u, (acc.2.2.2.2.1.getD u []).Nodup
  rev_iff : ∀ u v, u ∈ acc.2.2.2.2.2.getD v [] ↔ (u, v) ∈ acc.2.2.1
  rev_nodup : ∀ v, (acc.2.2.2.2.2.getD v []).Nodup
  host_lpOwner : ∀ hid hlp, hostLp.get? hid = some hlp → acc.1.get? hlp = some (.host hid)
  switch_egress_sub : ∀ lp, acc.2.2.2.1.contains lp → acc.1.contains lp

private theorem verifyLinkStep_preserves (hostLp : Std.HashMap Nat Nat)
    (expectedEdges : Std.HashSet (Endpoint × Endpoint))
    (linksAll : List LinkDecl) (l : LinkDecl) (hlMem : l ∈ linksAll)
    (acc out : LinkAcc) (hInv : LinkLoopInv hostLp expectedEdges linksAll acc)
    (hStep : verifyLinkStep hostLp expectedEdges l acc = .ok (.yield out)) :
    LinkLoopInv hostLp expectedEdges linksAll out ∧
    (∀ uv, uv ∈ out.2.2.1 ↔ uv ∈ acc.2.2.1 ∨ uv = (l.src, l.dst)) := by
  rcases acc with ⟨lpOwn, lId, lEp, swEg, fwd, rev⟩
  simp only [verifyLinkStep, require_bind_ok_iff] at hStep
  obtain ⟨hNotId, hNotEp, hInExp, hRest⟩ := hStep
  have hNotIdF : lId.contains l.linkId = false := by simpa using hNotId
  have hNotEpF : lEp.contains (l.src, l.dst) = false := by simpa using hNotEp
  have hNotEpMem : (l.src, l.dst) ∉ lEp := fun h => by
    rw [Std.HashMap.contains_iff_mem.mpr h] at hNotEpF; cases hNotEpF
  have hInExpMem : (l.src, l.dst) ∈ expectedEdges := Std.HashSet.contains_iff_mem.mp hInExp
  -- Split on `l.src` to extract `(lpOwn', swEg')` and the properties of `l.sendingLp`.
  have hBranch : ∃ lpOwn' swEg',
      out = (lpOwn', lId.insert l.linkId l, lEp.insert (l.src, l.dst) l, swEg',
        fwd.insert l.src (l.dst :: fwd.getD l.src []),
        rev.insert l.dst (l.src :: rev.getD l.dst [])) ∧
      (∀ k v, lpOwn.get? k = some v → lpOwn'.get? k = some v) ∧
      (∀ k v, swEg.get? k = some v → swEg'.get? k = some v) ∧
      lpOwn'.get? l.sendingLp = some l.src ∧
      (∀ hid, l.src = .host hid → hostLp.get? hid = some l.sendingLp) ∧
      (∀ sw, l.src = .switch sw → swEg'.get? l.sendingLp = some l) ∧
      (∀ lp, swEg'.contains lp → lpOwn'.contains lp) := by
    cases hSrc : l.src with
    | host hid =>
      simp only [hSrc] at hRest
      cases hHlp : hostLp.get? hid with
      | none =>
        simp only [hHlp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at hRest
      | some hlp =>
        simp only [hHlp, LeanGuard.Shared.require, bind, Except.bind, except_pure] at hRest
        by_cases hEqLp : l.sendingLp = hlp
        · simp only [hEqLp, decide_true, ↓reduceIte, Except.ok.injEq, ForInStep.yield.injEq] at hRest
          refine ⟨lpOwn, swEg, hRest.symm, fun _ _ h => h, fun _ _ h => h, ?_, ?_, ?_, hInv.switch_egress_sub⟩
          · rw [hEqLp]; exact hInv.host_lpOwner hid hlp hHlp
          · intro hid' hEq; cases hEq; rw [hEqLp]; exact hHlp
          · intro _ hEq; cases hEq
        · simp [hEqLp] at hRest
    | switch sw =>
      simp only [hSrc, LeanGuard.Shared.require, bind, Except.bind, except_pure] at hRest
      cases hOwn : lpOwn.contains l.sendingLp with
      | true => simp [hOwn] at hRest
      | false =>
        simp only [hOwn, Bool.not_false, ↓reduceIte, Except.ok.injEq, ForInStep.yield.injEq] at hRest
        have hNotOwnNone : lpOwn.get? l.sendingLp = none := by
          have := hm_contains_iff_isSome lpOwn l.sendingLp
          cases hG : lpOwn.get? l.sendingLp with
          | none => rfl
          | some _ => rw [hG] at this; simp [hOwn] at this
        have hNotSwNone : swEg.get? l.sendingLp = none := by
          cases hG : swEg.get? l.sendingLp with
          | none => rfl
          | some _ =>
            have hC : swEg.contains l.sendingLp = true := by
              rw [hm_contains_iff_isSome, hG]; rfl
            have := hInv.switch_egress_sub l.sendingLp hC
            rw [hOwn] at this; cases this
        refine ⟨lpOwn.insert l.sendingLp (.switch sw), swEg.insert l.sendingLp l, hRest.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k v hG
          rw [hm_get?_insert]
          by_cases hEq : l.sendingLp == k
          · have : l.sendingLp = k := beq_iff_eq.mp hEq
            subst this; rw [hNotOwnNone] at hG; cases hG
          · simp [hEq]; exact hG
        · intro k v hG
          rw [hm_get?_insert]
          by_cases hEq : l.sendingLp == k
          · have : l.sendingLp = k := beq_iff_eq.mp hEq
            subst this; rw [hNotSwNone] at hG; cases hG
          · simp [hEq]; exact hG
        · rw [hm_get?_insert]; simp
        · intro _ hEq; cases hEq
        · intro _ _; rw [hm_get?_insert]; simp
        · intro lp hC
          simp only [Std.HashMap.contains_insert, Bool.or_eq_true] at hC ⊢
          rcases hC with hEq | hOld
          · exact Or.inl hEq
          · exact Or.inr (hInv.switch_egress_sub lp hOld)
  obtain ⟨lpOwn', swEg', rfl, hOwnPres, hSwPres, hOwnL, hHostL, hSwL, hSwSub⟩ := hBranch
  have hIdNone : lId.get? l.linkId = none := by
    have := hm_contains_iff_isSome lId l.linkId
    cases hG : lId.get? l.linkId with
    | none => rfl
    | some _ => rw [hG] at this; simp [hNotIdF] at this
  refine ⟨?_, fun uv => by
    rw [Std.HashMap.mem_insert, beq_iff_eq]
    exact ⟨fun h => by rcases h with rfl | h'; exact Or.inr rfl; exact Or.inl h',
           fun h => by rcases h with h' | rfl; exact Or.inr h'; exact Or.inl rfl⟩⟩
  refine
    { byId_sub := fun id l' hG => by
        rw [hm_get?_insert] at hG
        by_cases hEq : l.linkId == id
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hG
          subst hG; exact ⟨hlMem, beq_iff_eq.mp hEq⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hG
          exact hInv.byId_sub id l' hG
      byEp_sub := fun uv hMem => by
        rw [Std.HashMap.mem_insert] at hMem
        rcases hMem with hEq | hOld
        · have : (l.src, l.dst) = uv := beq_iff_eq.mp hEq
          exact this ▸ hInExpMem
        · exact hInv.byEp_sub uv hOld
      byEp_spec := fun uv l' hG => by
        rw [hm_get?_insert] at hG
        by_cases hEq : (l.src, l.dst) == uv
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hG
          subst hG
          have hUv : (l.src, l.dst) = uv := beq_iff_eq.mp hEq
          rcases uv with ⟨u, v⟩
          cases hUv
          exact ⟨hlMem, rfl, rfl, by rw [hm_get?_insert]; simp, hOwnL, hHostL, hSwL⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hG
          obtain ⟨hMem', hS', hD', hId', hOwn', hH', hSw'⟩ := hInv.byEp_spec uv l' hG
          refine ⟨hMem', hS', hD', ?_, hOwnPres _ _ hOwn', hH', fun sw hSwEq => hSwPres _ _ (hSw' sw hSwEq)⟩
          rw [hm_get?_insert]
          by_cases hIdEq : l.linkId == l'.linkId
          · have : l.linkId = l'.linkId := beq_iff_eq.mp hIdEq
            rw [← this, hIdNone] at hId'; cases hId'
          · simp [hIdEq]; exact hId'
      fwd_iff := fun u v => by
        rw [Std.HashMap.getD_insert, Std.HashMap.mem_insert]
        by_cases hEq : l.src == u
        · have : l.src = u := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, hInv.fwd_iff, beq_iff_eq, Prod.mk.injEq, true_and]
          exact ⟨fun h => by rcases h with rfl | h'; exact Or.inl rfl; exact Or.inr h',
                 fun h => by rcases h with rfl | h'; exact Or.inl rfl; exact Or.inr h'⟩
        · have hNe : l.src ≠ u := fun h => hEq (beq_iff_eq.mpr h)
          simp only [hEq, Bool.false_eq_true, ↓reduceIte, hInv.fwd_iff, beq_iff_eq, Prod.mk.injEq, hNe, false_and, false_or]
      fwd_nodup := fun u => by
        rw [Std.HashMap.getD_insert]
        by_cases hEq : l.src == u
        · have : l.src = u := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨fun hIn => hNotEpMem ((hInv.fwd_iff l.src l.dst).mp hIn), hInv.fwd_nodup l.src⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact hInv.fwd_nodup u
      rev_iff := fun u v => by
        rw [Std.HashMap.getD_insert, Std.HashMap.mem_insert]
        by_cases hEq : l.dst == v
        · have : l.dst = v := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, hInv.rev_iff, beq_iff_eq, Prod.mk.injEq, and_true]
          exact ⟨fun h => by rcases h with rfl | h'; exact Or.inl rfl; exact Or.inr h',
                 fun h => by rcases h with rfl | h'; exact Or.inl rfl; exact Or.inr h'⟩
        · have hNe : l.dst ≠ v := fun h => hEq (beq_iff_eq.mpr h)
          simp only [hEq, Bool.false_eq_true, ↓reduceIte, hInv.rev_iff, beq_iff_eq, Prod.mk.injEq, hNe, and_false, false_or]
      rev_nodup := fun v => by
        rw [Std.HashMap.getD_insert]
        by_cases hEq : l.dst == v
        · have : l.dst = v := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨fun hIn => hNotEpMem ((hInv.rev_iff l.src l.dst).mp hIn), hInv.rev_nodup l.dst⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
          exact hInv.rev_nodup v
      host_lpOwner := fun hid hlp hG => hOwnPres _ _ (hInv.host_lpOwner hid hlp hG)
      switch_egress_sub := hSwSub }

theorem verifyLinkLoop_sound (hostLp : Std.HashMap Nat Nat)
    (expectedEdges : Std.HashSet (Endpoint × Endpoint))
    (ls linksAll : List LinkDecl) (hSub : ∀ l ∈ ls, l ∈ linksAll)
    (acc out : LinkAcc) (hInv : LinkLoopInv hostLp expectedEdges linksAll acc)
    (hLoop : (forIn ls acc (verifyLinkStep hostLp expectedEdges) : Except String LinkAcc) = .ok out) :
    LinkLoopInv hostLp expectedEdges linksAll out ∧
    (∀ uv, uv ∈ out.2.2.1 ↔ uv ∈ acc.2.2.1 ∨ ∃ l ∈ ls, uv = (l.src, l.dst)) := by
  induction ls generalizing acc with
  | nil =>
    simp only [List.forIn_nil, except_pure, Except.ok.injEq] at hLoop
    subst hLoop
    exact ⟨hInv, by simp⟩
  | cons l ls ih =>
    rw [List.forIn_cons] at hLoop
    cases hS : verifyLinkStep hostLp expectedEdges l acc with
    | error e => simp [hS, bind, Except.bind] at hLoop
    | ok step =>
      cases step with
      | done d =>
        -- `verifyLinkStep` never returns `.done`
        rcases acc with ⟨lpOwn, lId, lEp, swEg, fwd, rev⟩
        unfold verifyLinkStep at hS
        simp only [LeanGuard.Shared.require, bind, Except.bind, except_pure] at hS
        cases h1 : lId.contains l.linkId
        · simp only [h1, Bool.not_false, ↓reduceIte] at hS
          cases h2 : lEp.contains (l.src, l.dst)
          · simp only [h2, Bool.not_false, ↓reduceIte] at hS
            cases h3 : expectedEdges.contains (l.src, l.dst)
            · simp [h3] at hS
            · simp only [h3, ↓reduceIte] at hS
              cases hSrc : l.src with
              | host hid =>
                simp only [hSrc] at hS
                cases hH : hostLp.get? hid with
                | none =>
                  rw [hH] at hS
                  simp only [throw, throwThe, MonadExceptOf.throw] at hS
                  cases hS
                | some hlp =>
                  rw [hH] at hS
                  dsimp only at hS
                  by_cases hEq : l.sendingLp = hlp <;>
                    simp [hEq, throw, throwThe, MonadExceptOf.throw] at hS
              | switch sw =>
                simp only [hSrc] at hS
                split at hS <;> cases hS
          · simp [h2] at hS
        · simp [h1] at hS
      | yield mid =>
        simp only [hS, bind, Except.bind] at hLoop
        obtain ⟨hMidInv, hMidMem⟩ := verifyLinkStep_preserves hostLp expectedEdges linksAll l
          (hSub l List.mem_cons_self) acc mid hInv hS
        obtain ⟨hOutInv, hOutMem⟩ := ih (fun x hx => hSub x (List.mem_cons_of_mem l hx)) mid hMidInv hLoop
        refine ⟨hOutInv, fun uv => ?_⟩
        rw [hOutMem uv, hMidMem uv]
        constructor
        · rintro ((hA | rfl) | ⟨l', hl', rfl⟩)
          · exact Or.inl hA
          · exact Or.inr ⟨l, List.mem_cons_self, rfl⟩
          · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', rfl⟩
        · rintro (hA | ⟨l', hl', rfl⟩)
          · exact Or.inl (Or.inl hA)
          · rcases List.mem_cons.mp hl' with rfl | hl''
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨l', hl'', rfl⟩

/-- Completeness of the link loop when link IDs, endpoints, and switch LPs are valid and distinct. -/
theorem verifyLinkLoop_complete (hostLp : Std.HashMap Nat Nat)
    (expectedEdges : Std.HashSet (Endpoint × Endpoint))
    (ls : List LinkDecl) (acc : LinkAcc)
    (hIdNd : (ls.map (·.linkId)).Nodup)
    (hEpNd : (ls.map fun l => (l.src, l.dst)).Nodup)
    (hSwLpNd : ((ls.filter fun l => match l.src with | .switch _ => true | .host _ => false).map (·.sendingLp)).Nodup)
    (hIdFresh : ∀ l ∈ ls, !acc.2.1.contains l.linkId)
    (hEpFresh : ∀ l ∈ ls, !acc.2.2.1.contains (l.src, l.dst))
    (hExp : ∀ l ∈ ls, (l.src, l.dst) ∈ expectedEdges)
    (hHost : ∀ l ∈ ls, ∀ hid, l.src = .host hid → hostLp.get? hid = some l.sendingLp)
    (hSwFresh : ∀ l ∈ ls, ∀ sw, l.src = .switch sw → !acc.1.contains l.sendingLp) :
    ∃ out, (forIn ls acc (verifyLinkStep hostLp expectedEdges) : Except String LinkAcc) = .ok out ∧
      out.2.2.1.size = acc.2.2.1.size + ls.length := by
  induction ls generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons l ls ih =>
    rcases acc with ⟨lpOwn, lId, lEp, swEg, fwd, rev⟩
    obtain ⟨hIdNotIn, hIdNd'⟩ := List.nodup_cons.mp hIdNd
    obtain ⟨hEpNotIn, hEpNd'⟩ := List.nodup_cons.mp hEpNd
    have h1 := hIdFresh l List.mem_cons_self
    have h2 := hEpFresh l List.mem_cons_self
    have h3 : expectedEdges.contains (l.src, l.dst) = true :=
      Std.HashSet.contains_iff_mem.mpr (hExp l List.mem_cons_self)
    have hSizeIns : (lEp.insert (l.src, l.dst) l).size = lEp.size + 1 := by
      rw [Std.HashMap.size_insert]
      have hCFalse : lEp.contains (l.src, l.dst) = false := by simpa using h2
      have hNotMem : (l.src, l.dst) ∉ lEp := fun h => by
        rw [Std.HashMap.contains_iff_mem.mpr h] at hCFalse; cases hCFalse
      simp [hNotMem]
    rw [List.forIn_cons]
    cases hSrc : l.src with
    | host hid =>
      have hHlp := hHost l List.mem_cons_self hid hSrc
      have hSwNd' : ((ls.filter fun l => match l.src with | .switch _ => true | .host _ => false).map (·.sendingLp)).Nodup := by
        simpa [hSrc] using hSwLpNd
      set nextAcc : LinkAcc := (lpOwn, lId.insert l.linkId l, lEp.insert (l.src, l.dst) l, swEg,
        fwd.insert l.src (l.dst :: fwd.getD l.src []), rev.insert l.dst (l.src :: rev.getD l.dst []))
      have hStep : verifyLinkStep hostLp expectedEdges l (lpOwn, lId, lEp, swEg, fwd, rev) =
          .ok (.yield nextAcc) := by
        unfold verifyLinkStep
        have h2' : (!lEp.contains (.host hid, l.dst)) = true := by rwa [← hSrc]
        have h3' : expectedEdges.contains (.host hid, l.dst) = true := by rwa [← hSrc]
        simp only [nextAcc, hSrc, LeanGuard.Shared.require, bind, Except.bind, except_pure, h1, h2',
          h3', hHlp, decide_true, ↓reduceIte]
      rw [hStep]
      simp only [bind, Except.bind]
      obtain ⟨out, hOut, hSz⟩ := ih nextAcc hIdNd' hEpNd' hSwNd'
        (fun l' hl' => by
          have hNe : l.linkId ≠ l'.linkId := fun h => hIdNotIn (List.mem_map.mpr ⟨l', hl', h.symm⟩)
          simpa [nextAcc, Std.HashMap.contains_insert, beq_false_of_ne hNe] using hIdFresh l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => by
          have hNe : (l.src, l.dst) ≠ (l'.src, l'.dst) := fun h => hEpNotIn (List.mem_map.mpr ⟨l', hl', h.symm⟩)
          simpa [nextAcc, Std.HashMap.contains_insert, beq_false_of_ne hNe] using hEpFresh l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => hExp l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => hHost l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => hSwFresh l' (List.mem_cons_of_mem l hl'))
      exact ⟨out, hOut, by rw [hSz]; dsimp only [nextAcc]; rw [hSizeIns]; simp; omega⟩
    | switch sw =>
      have hSwF := hSwFresh l List.mem_cons_self sw hSrc
      simp only [List.filter_cons, hSrc, ↓reduceIte, List.map_cons, List.nodup_cons] at hSwLpNd
      obtain ⟨hSwNotIn, hSwNd'⟩ := hSwLpNd
      set nextAcc : LinkAcc := (lpOwn.insert l.sendingLp l.src, lId.insert l.linkId l,
        lEp.insert (l.src, l.dst) l, swEg.insert l.sendingLp l,
        fwd.insert l.src (l.dst :: fwd.getD l.src []), rev.insert l.dst (l.src :: rev.getD l.dst []))
      have hStep : verifyLinkStep hostLp expectedEdges l (lpOwn, lId, lEp, swEg, fwd, rev) =
          .ok (.yield nextAcc) := by
        unfold verifyLinkStep
        have h2' : (!lEp.contains (.switch sw, l.dst)) = true := by rwa [← hSrc]
        have h3' : expectedEdges.contains (.switch sw, l.dst) = true := by rwa [← hSrc]
        simp only [nextAcc, hSrc, LeanGuard.Shared.require, bind, Except.bind, except_pure, h1, h2',
          h3', hSwF, ↓reduceIte]
      rw [hStep]
      simp only [bind, Except.bind]
      obtain ⟨out, hOut, hSz⟩ := ih nextAcc hIdNd' hEpNd' hSwNd'
        (fun l' hl' => by
          have hNe : l.linkId ≠ l'.linkId := fun h => hIdNotIn (List.mem_map.mpr ⟨l', hl', h.symm⟩)
          simpa [nextAcc, Std.HashMap.contains_insert, beq_false_of_ne hNe] using hIdFresh l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => by
          have hNe : (l.src, l.dst) ≠ (l'.src, l'.dst) := fun h => hEpNotIn (List.mem_map.mpr ⟨l', hl', h.symm⟩)
          simpa [nextAcc, Std.HashMap.contains_insert, beq_false_of_ne hNe] using hEpFresh l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => hExp l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' => hHost l' (List.mem_cons_of_mem l hl'))
        (fun l' hl' sw' hSw' => by
          have hNe : l.sendingLp ≠ l'.sendingLp := fun h =>
            hSwNotIn (List.mem_map.mpr ⟨l', List.mem_filter.mpr ⟨hl', by simp [hSw']⟩, h.symm⟩)
          simpa [nextAcc, Std.HashMap.contains_insert, beq_false_of_ne hNe] using hSwFresh l' (List.mem_cons_of_mem l hl') sw' hSw')
      exact ⟨out, hOut, by rw [hSz]; dsimp only [nextAcc]; rw [hSizeIns]; simp; omega⟩

/-- An accepted link was not seen before, and it is the only endpoint pair the step adds. -/
private theorem link_step {hostLp : Std.HashMap Nat Nat} {ee : Std.HashSet (Endpoint × Endpoint)}
    {l : LinkDecl} {acc : LinkAcc} {step : ForInStep LinkAcc}
    (h : verifyLinkStep hostLp ee l acc = .ok step) :
    ∃ mid, step = .yield mid ∧ (l.src, l.dst) ∉ acc.2.2.1 ∧
      ∀ uv, uv ∈ mid.2.2.1 ↔ uv ∈ acc.2.2.1 ∨ uv = (l.src, l.dst) := by
  obtain ⟨lpOwn, lId, lEp, swEg, fwd, rev⟩ := acc
  simp only [verifyLinkStep, require_bind_ok_iff] at h
  obtain ⟨_, hNew, _, h⟩ := h
  have hNotIn : (l.src, l.dst) ∉ lEp := fun hIn => by
    rw [Std.HashMap.contains_iff_mem.mpr hIn] at hNew; cases hNew
  have hAdd : ∀ uv, uv ∈ lEp.insert (l.src, l.dst) l ↔ uv ∈ lEp ∨ uv = (l.src, l.dst) := by
    intro uv
    rw [Std.HashMap.mem_insert, beq_iff_eq]
    exact ⟨fun h => h.symm.imp id Eq.symm, fun h => (h.imp id Eq.symm).symm⟩
  cases hSrc : l.src with
  | host hid =>
    rw [hSrc] at h
    dsimp only at h
    cases hG : hostLp.get? hid with
    | none => rw [hG] at h; cases h
    | some hlp =>
      rw [hG] at h
      dsimp only at h
      rw [require_bind_ok_iff] at h
      cases h.2
      rw [← hSrc]
      exact ⟨_, rfl, hNotIn, fun uv => by dsimp only; rw [hSrc]; rw [hSrc] at hAdd; exact hAdd uv⟩
  | switch sw =>
    rw [hSrc] at h
    dsimp only at h
    rw [require_bind_ok_iff] at h
    cases h.2
    rw [← hSrc]
    exact ⟨_, rfl, hNotIn, fun uv => by dsimp only; rw [hSrc]; rw [hSrc] at hAdd; exact hAdd uv⟩

/-- The accepted links have distinct endpoint pairs. -/
private theorem links_nodup_of_loop {hostLp : Std.HashMap Nat Nat} {ee : Std.HashSet (Endpoint × Endpoint)} :
    ∀ (ls : List LinkDecl) (acc out : LinkAcc),
      (forIn ls acc (verifyLinkStep hostLp ee) : Except String LinkAcc) = .ok out →
      (ls.map fun l => (l.src, l.dst)).Nodup ∧ ∀ l ∈ ls, (l.src, l.dst) ∉ acc.2.2.1
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | l :: ls, acc, out, h => by
    rw [List.forIn_cons] at h
    cases hS : verifyLinkStep hostLp ee l acc with
    | error e => rw [hS] at h; cases h
    | ok step =>
      obtain ⟨mid, rfl, hNew, hAdd⟩ := link_step hS
      rw [hS] at h
      obtain ⟨hNd, hFresh⟩ := links_nodup_of_loop ls mid out h
      refine ⟨List.nodup_cons.mpr ⟨fun hIn => ?_, hNd⟩, fun l' hl' => ?_⟩
      · obtain ⟨l', hl', he⟩ := List.mem_map.mp hIn
        exact hFresh l' hl' ((hAdd _).mpr (Or.inr he))
      · rcases List.mem_cons.mp hl' with rfl | hl'
        · exact hNew
        · exact fun hIn => hFresh l' hl' ((hAdd _).mpr (Or.inl hIn))

/-- Helper tying the final `linkByEndpoints.size != expectedEdges.size` check to `FabricModel`. -/
theorem finish_verifyFabric {m : Manifest} {Edge : Endpoint → Endpoint → Prop}
    {hostAttach hostLp : Std.HashMap Nat Nat} {lpOwner : Std.HashMap Nat Endpoint}
    {expectedEdges : Std.HashSet (Endpoint × Endpoint)} {out : LinkAcc}
    (hNdId : (m.hosts.map (·.hostId)).Nodup)
    (hNdLp : (m.hosts.map (·.hostLp)).Nodup)
    (hHa : ∀ hid sw, hostAttach.get? hid = some sw ↔ ∃ h ∈ m.hosts, h.hostId = hid ∧ h.switchId = sw)
    (hHl : ∀ hid hlp, hostLp.get? hid = some hlp ↔ ∃ h ∈ m.hosts, h.hostId = hid ∧ h.hostLp = hlp)
    (hLo : ∀ lp ep, lpOwner.get? lp = some ep ↔ ∃ h ∈ m.hosts, h.hostLp = lp ∧ ep = .host h.hostId)
    (hEdge : ∀ uv, uv ∈ expectedEdges ↔ Edge uv.1 uv.2)
    (hLoop : (forIn m.links (lpOwner, {}, {}, {}, {}, {})
      (verifyLinkStep hostLp expectedEdges) : Except String LinkAcc) = .ok out)
    (hSz : out.2.2.1.size = expectedEdges.size) :
    FabricModel m Edge
      { hostAttach, hostLp, linkById := out.2.1, linkByEndpoints := out.2.2.1,
        lpOwner := out.1, switchLpEgress := out.2.2.2.1,
        fwdAdj := out.2.2.2.2.1, revAdj := out.2.2.2.2.2 } := by
  have hInitInv : LinkLoopInv hostLp expectedEdges m.links (lpOwner, {}, {}, {}, {}, {}) :=
    { byId_sub := by simp
      byEp_sub := by simp
      byEp_spec := by simp
      fwd_iff := by simp
      fwd_nodup := by intro u; simp
      rev_iff := by simp
      rev_nodup := by intro v; simp
      host_lpOwner := fun hid hlp hG => by
        obtain ⟨h, hh, rfl, rfl⟩ := (hHl hid hlp).mp hG
        exact (hLo h.hostLp (.host h.hostId)).mpr ⟨h, hh, rfl, rfl⟩
      switch_egress_sub := by simp }
  obtain ⟨hOutInv, _⟩ := verifyLinkLoop_sound hostLp expectedEdges m.links m.links (fun _ h => h)
    _ out hInitInv hLoop
  have hExact : ∀ uv, uv ∈ out.2.2.1 ↔ uv ∈ expectedEdges :=
    hashMap_size_eq_hashSet_size_subset out.2.2.1 expectedEdges hOutInv.byEp_sub hSz
  exact
    { hosts_nodup := hNdId
      hostLp_nodup := hNdLp
      links_nodup := (links_nodup_of_loop m.links _ out hLoop).1
      hostAttach_iff := hHa
      hostLp_iff := hHl
      linkByEndpoints_mem := fun uv => (hExact uv).trans (hEdge uv)
      linkByEndpoints_spec := hOutInv.byEp_spec
      fwdAdj_iff := fun u v => (hOutInv.fwd_iff u v).trans ((hExact (u, v)).trans (hEdge (u, v)))
      fwdAdj_nodup := hOutInv.fwd_nodup
      revAdj_iff := fun u v => (hOutInv.rev_iff u v).trans ((hExact (u, v)).trans (hEdge (u, v)))
      revAdj_nodup := hOutInv.rev_nodup }

/-! ## 5. ShortestPath binary-heap BFS (`popNearest` and `shortestPaths`) -/

/-- Binary min-heap invariant on `(distance, switch)` pairs. -/
def HeapInv (h : Array (Nat × Nat)) : Prop :=
  ∀ k, 0 < k → k < h.size → h[(k - 1) / 2]!.1 ≤ h[k]!.1

theorem heapInv_min {h : Array (Nat × Nat)} (hInv : HeapInv h) (i : Nat) (hi : i < h.size) :
    h[0]!.1 ≤ h[i]!.1 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ i =>
      have hParLt : i / 2 < i + 1 := Nat.lt_succ_of_le (Nat.div_le_self i 2)
      have hStep := hInv (i + 1) (Nat.succ_pos i) hi
      simp only [Nat.add_sub_cancel] at hStep
      exact Nat.le_trans (ih (i / 2) hParLt (Nat.lt_trans hParLt hi)) hStep

theorem heapInv_pop {h : Array (Nat × Nat)} (hInv : HeapInv h) : HeapInv h.pop := by
  intro k hk hLt
  have hSize : h.pop.size = h.size - 1 := Array.size_pop
  have hKLt : k < h.size := by omega
  have hPLt : (k - 1) / 2 < h.pop.size := by omega
  have hPOrig : (k - 1) / 2 < h.size := by omega
  have h1 : h.pop[(k - 1) / 2]! = h[(k - 1) / 2]! := by
    rw [getElem!_pos h.pop ((k - 1) / 2) hPLt, getElem!_pos h ((k - 1) / 2) hPOrig, Array.getElem_pop]
  have h2 : h.pop[k]! = h[k]! := by
    rw [getElem!_pos h.pop k hLt, getElem!_pos h k hKLt, Array.getElem_pop]
  rw [h1, h2]
  exact hInv k hk hKLt

theorem heapInv_push_ge {h : Array (Nat × Nat)} (hInv : HeapInv h) (x : Nat × Nat)
    (hGe : ∀ i < h.size, h[i]!.1 ≤ x.1) : HeapInv (h.push x) := by
  intro k hk hLt
  have hSize : (h.push x).size = h.size + 1 := Array.size_push x
  have hPLt : (k - 1) / 2 < h.size := by omega
  have hPar : (h.push x)[(k - 1) / 2]! = h[(k - 1) / 2]! := by
    rw [getElem!_pos (h.push x) ((k - 1) / 2) (by omega), Array.getElem_push_lt hPLt,
        getElem!_pos h ((k - 1) / 2) hPLt]
  rw [hPar]
  by_cases hEq : k = h.size
  · subst hEq
    have hLast : (h.push x)[h.size]! = x := by
      rw [getElem!_pos (h.push x) h.size (by omega), Array.getElem_push_eq]
    rw [hLast]
    exact hGe ((h.size - 1) / 2) hPLt
  · have hKLt : k < h.size := by omega
    have hCur : (h.push x)[k]! = h[k]! := by
      rw [getElem!_pos (h.push x) k (by omega), Array.getElem_push_lt hKLt, getElem!_pos h k hKLt]
    rw [hCur]
    exact hInv k hk hKLt

/-- Sift-down state invariant during `popNearest`. -/
private structure SiftInv (orig : Array (Nat × Nat)) (last : Nat × Nat)
    (h : Array (Nat × Nat)) (i : Nat) : Prop where
  size_eq : h.size = orig.size
  i_lt : i < h.size
  -- Placing `last` at `i` gives a permutation of `last :: orig.toList.tail`.
  perm_tail : (h.set! i last).toList.Perm (last :: orig.toList.tail)
  -- Every node with parent not equal to `i` satisfies the heap property.
  heap_else : ∀ k, 0 < k → k < h.size → k ≠ i → (k - 1) / 2 ≠ i → h[(k - 1) / 2]!.1 ≤ h[k]!.1
  -- The parent of `i` (if `i > 0`) is ≤ `last` and ≤ both children of `i`.
  parent_le_last : 0 < i → h[(i - 1) / 2]!.1 ≤ last.1
  parent_le_child : 0 < i → ∀ c, 0 < c → c < h.size → (c - 1) / 2 = i → h[(i - 1) / 2]!.1 ≤ h[c]!.1

private theorem sift_finalize {orig : Array (Nat × Nat)} {last : Nat × Nat}
    {h : Array (Nat × Nat)} {i : Nat} (inv : SiftInv orig last h i)
    (hDone : ∀ c, 0 < c → c < h.size → (c - 1) / 2 = i → last.1 ≤ h[c]!.1) :
    HeapInv (h.set! i last) := by
  intro k hk hLt
  rw [array_size_set!] at hLt
  have hPLt : (k - 1) / 2 < h.size := by omega
  by_cases hK : k = i
  · subst hK
    have hPNe : k ≠ (k - 1) / 2 := by omega
    rw [array_getElem!_set!_ne h k ((k - 1) / 2) last hPNe,
        array_getElem!_set!_eq h k last inv.i_lt]
    exact inv.parent_le_last hk
  · by_cases hP : (k - 1) / 2 = i
    · rw [hP, array_getElem!_set!_eq h i last inv.i_lt,
          array_getElem!_set!_ne h i k last (Ne.symm hK)]
      exact hDone k hk hLt hP
    · rw [array_getElem!_set!_ne h i ((k - 1) / 2) last (Ne.symm hP),
          array_getElem!_set!_ne h i k last (Ne.symm hK)]
      exact inv.heap_else k hk hLt hK hP

private theorem set_swap_perm {α : Type} [Inhabited α] (h : Array α) (i j : Nat) (x : α)
    (hi : i < h.size) (hj : j < h.size) :
    ((h.set! i h[j]!).set! j x).toList.Perm (h.set! i x).toList := by
  rw [array_toList_set!, array_toList_set!, array_toList_set!]
  have hi' : i < h.toList.length := by simpa using hi
  have hj' : j < h.toList.length := by simpa using hj
  have hEqJ : h[j]! = h.toList[j] := by rw [← Array.getElem!_toList, getElem!_pos h.toList j hj']
  rw [hEqJ]
  exact list_set_swap_perm h.toList i j x hi' hj'

private theorem sift_step {orig : Array (Nat × Nat)} {last : Nat × Nat}
    {h : Array (Nat × Nat)} {i child : Nat}
    (inv : SiftInv orig last h i)
    (hCPos : 0 < child)
    (hCLt : child < h.size)
    (hCPar : (child - 1) / 2 = i)
    (hCMin : ∀ c, 0 < c → c < h.size → (c - 1) / 2 = i → h[child]!.1 ≤ h[c]!.1)
    (hLe : h[child]!.1 ≤ last.1) :
    SiftInv orig last (h.set! i h[child]!) child := by
  have hSz : (h.set! i h[child]!).size = h.size := array_size_set! _ _ _
  refine
    { size_eq := hSz.trans inv.size_eq
      i_lt := by omega
      perm_tail := (set_swap_perm h i child last inv.i_lt hCLt).trans inv.perm_tail
      heap_else := ?_
      parent_le_last := ?_
      parent_le_child := ?_ }
  · intro k hk hLt hKNe hPNe
    rw [hSz] at hLt
    by_cases hKI : k = i
    · subst hKI
      have hParNeI : k ≠ (k - 1) / 2 := by omega
      rw [array_getElem!_set!_ne h k ((k - 1) / 2) _ hParNeI,
          array_getElem!_set!_eq h k _ inv.i_lt]
      exact inv.parent_le_child hk child hCPos hCLt hCPar
    · by_cases hPI : (k - 1) / 2 = i
      · rw [hPI, array_getElem!_set!_eq h i _ inv.i_lt,
            array_getElem!_set!_ne h i k _ (Ne.symm hKI)]
        exact hCMin k hk hLt hPI
      · rw [array_getElem!_set!_ne h i ((k - 1) / 2) _ (Ne.symm hPI),
            array_getElem!_set!_ne h i k _ (Ne.symm hKI)]
        exact inv.heap_else k hk hLt hKI hPI
  · intro _
    rw [hCPar, array_getElem!_set!_eq h i _ inv.i_lt]
    exact hLe
  · intro _ c _ hLt hPar
    rw [hSz] at hLt
    have hCNeI : c ≠ i := by omega
    rw [hCPar, array_getElem!_set!_eq h i _ inv.i_lt,
        array_getElem!_set!_ne h i c _ (Ne.symm hCNeI)]
    have := inv.heap_else c (by omega) hLt hCNeI (by omega)
    rwa [hPar] at this

/-- `popNearest` removes the root of a min-heap, preserving `HeapInv` and all remaining elements. -/
theorem popNearest_spec {heap : Array (Nat × Nat)} (hPos : 0 < heap.size) (hInv : HeapInv heap) :
    (popNearest heap).size = heap.size - 1 ∧
    HeapInv (popNearest heap) ∧
    (popNearest heap).toList.Perm heap.toList.tail := by
  unfold popNearest
  set last := heap.back!
  set orig := heap.pop
  have hOrigSz : orig.size = heap.size - 1 := Array.size_pop
  by_cases hEmpty : orig.isEmpty
  · have hSz0 : orig.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmpty
    have hHeap1 : heap.size = 1 := by omega
    simp only [Id.run, hEmpty, ↓reduceIte, pure]
    refine ⟨by omega, fun k hk hLt => by omega, ?_⟩
    have hTailLen : heap.toList.tail.length = 0 := by
      rw [List.length_tail, ← Array.size_eq_length_toList, hHeap1]
    have hTailNil : heap.toList.tail = [] := List.eq_nil_of_length_eq_zero hTailLen
    have hOrigNil : orig.toList = [] := List.eq_nil_of_length_eq_zero (by rw [← Array.size_eq_length_toList, hSz0])
    rw [hOrigNil, hTailNil]
  · have hOrigPos : 0 < orig.size := by
      by_contra hLe
      have : orig.size = 0 := by omega
      exact hEmpty (Array.isEmpty_iff_size_eq_zero.mpr this)
    -- Initial sift invariant at `i = 0`: `orig.set! 0 last` is a permutation of `heap.toList.tail`.
    have hHeapSplit : heap.toList = orig.toList ++ [last] := by
      have hNe : heap.toList ≠ [] := fun hN => by
        have : heap.size = 0 := by rw [Array.size_eq_length_toList, hN]; rfl
        omega
      have hBack : last = heap.toList.getLast hNe := by
        rw [List.getLast_eq_getElem]
        dsimp only [last]
        rw [Array.back!, ← Array.getElem!_toList,
            getElem!_pos heap.toList (heap.size - 1) (by rw [Array.length_toList]; omega)]
        simp [Array.length_toList]
      have hDropLast : ∀ (l : List (Nat × Nat)) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
          intro _
          cases as with
          | nil => rfl
          | cons b bs =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append,
              List.getLast_cons (List.cons_ne_nil b bs)]
            exact congrArg (a :: ·) (ih (List.cons_ne_nil b bs))
      rw [hBack, Array.toList_pop]
      exact (hDropLast heap.toList hNe).symm
    have hOrigTail : (orig.set! 0 last).toList.Perm (last :: orig.toList.tail) := by
      rw [array_toList_set!]
      cases hL : orig.toList with
      | nil =>
        have : orig.size = 0 := by rw [Array.size_eq_length_toList, hL]; rfl
        omega
      | cons x xs =>
        simp
    have hTailEq : (last :: orig.toList.tail).Perm heap.toList.tail := by
      cases hL : orig.toList with
      | nil =>
        have : orig.size = 0 := by rw [Array.size_eq_length_toList, hL]; rfl
        omega
      | cons x xs =>
        rw [hHeapSplit, hL, List.cons_append, List.tail_cons, List.tail_cons]
        exact (List.perm_append_singleton last xs).symm
    have hInitInv : SiftInv orig last orig 0 :=
      { size_eq := rfl
        i_lt := hOrigPos
        perm_tail := hOrigTail
        heap_else := fun k hk hLt _ _ => heapInv_pop hInv k hk hLt
        parent_le_last := fun h => by omega
        parent_le_child := fun h => by omega }
    -- Prove the `for _ in [:orig.size]` sift loop finishes with `SiftInv` and `Done`.
    let stepFn : Nat → (Array (Nat × Nat) × Nat) → Id (ForInStep (Array (Nat × Nat) × Nat)) :=
      fun _ st =>
        let h := st.1; let i := st.2
        let l := 2 * i + 1
        let r := l + 1
        if l ≥ h.size then pure (.done (h, i))
        else
          let child := if r < h.size && h[r]!.1 ≤ h[l]!.1 then r else l
          if last.1 < h[child]!.1 then pure (.done (h, i))
          else pure (.yield (h.set! i h[child]!, child))
    have hLoop : ∀ (n : Nat) (k : Nat) (h : Array (Nat × Nat)) (i : Nat),
        SiftInv orig last h i → i + n ≥ h.size →
        let res := (forIn (List.range' k n) (h, i) stepFn : Id (Array (Nat × Nat) × Nat))
        SiftInv orig last res.1 res.2 ∧
        (∀ c, 0 < c → c < res.1.size → (c - 1) / 2 = res.2 → last.1 ≤ res.1[c]!.1) := by
      intro n
      induction n with
      | zero =>
        intro k h i inv hGe
        have := inv.i_lt
        omega
      | succ n ih =>
        intro k h i inv hGe
        rw [List.range'_succ, List.forIn_cons]
        dsimp only [stepFn]
        by_cases hL : 2 * i + 1 ≥ h.size
        · simp only [hL, ↓reduceIte]
          dsimp only [bind, pure]
          refine ⟨inv, fun c hCPos hCLt hCPar => ?_⟩
          omega
        · simp only [hL, ↓reduceIte]
          set l := 2 * i + 1
          set r := l + 1
          set child := if r < h.size && h[r]!.1 ≤ h[l]!.1 then r else l
          have hCPos : 0 < child := by dsimp only [child]; split <;> omega
          have hCLt : child < h.size := by
            dsimp only [child]; split <;> rename_i hCond
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond; exact hCond.1
            · omega
          have hCPar : (child - 1) / 2 = i := by
            dsimp only [child]; split <;> omega
          have hCMin : ∀ c, 0 < c → c < h.size → (c - 1) / 2 = i → h[child]!.1 ≤ h[c]!.1 := by
            intro c hPosC hLt hPar
            have hCases : c = l ∨ c = r := by omega
            dsimp only [child]
            split
            · rename_i hCond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
              rcases hCases with rfl | rfl
              · exact hCond.2
              · exact Nat.le_refl _
            · rename_i hCond
              rcases hCases with rfl | rfl
              · exact Nat.le_refl _
              · have : ¬ h[r]!.1 ≤ h[l]!.1 := by
                  intro hLe
                  exact hCond (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hLt, decide_eq_true hLe⟩)
                omega
          by_cases hStop : last.1 < h[child]!.1
          · simp only [hStop, ↓reduceIte]
            dsimp only [bind, pure]
            refine ⟨inv, fun c hPosC hLt hPar => Nat.le_trans (Nat.le_of_lt hStop) (hCMin c hPosC hLt hPar)⟩
          · simp only [hStop, ↓reduceIte]
            dsimp only [bind, pure]
            have inv' := sift_step inv hCPos hCLt hCPar hCMin (by omega)
            have hGt : i + 1 ≤ child := by dsimp only [child]; split <;> omega
            have hSz' : (h.set! i h[child]!).size = h.size := array_size_set! _ _ _
            exact ih (k + 1) (h.set! i h[child]!) child inv' (by omega)
    have hRange : (forIn [0:orig.size] (orig, 0) stepFn : Id (Array (Nat × Nat) × Nat)) =
        (forIn (List.range' 0 orig.size) (orig, 0) stepFn : Id (Array (Nat × Nat) × Nat)) := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp [Std.Legacy.Range.size]
    simp only [Id.run, hEmpty, Bool.false_eq_true, ↓reduceIte, pure]
    change let res := (forIn [0:orig.size] (orig, 0) stepFn : Id (Array (Nat × Nat) × Nat))
      (res.1.set! res.2 last).size = heap.size - 1 ∧
      HeapInv (res.1.set! res.2 last) ∧
      (res.1.set! res.2 last).toList.Perm heap.toList.tail
    rw [hRange]
    obtain ⟨invF, doneF⟩ := hLoop orig.size 0 orig 0 hInitInv (by omega)
    refine ⟨?_, sift_finalize invF doneF, invF.perm_tail.trans hTailEq⟩
    rw [array_size_set!, invF.size_eq, hOrigSz]

/-- Exact BFS invariant for `shortestPaths` over a switch graph `g : ShortestSpec.Graph`. -/
private structure BfsSearchInv (g : ShortestSpec.Graph) (adj : Std.HashMap Nat (List Nat))
    (src : Nat) (paths : Std.HashMap Nat (List Nat)) (heap : Array (Nat × Nat))
    (popped : Nat) : Prop where
  -- `heap` is a min-heap whose entries all lie in `{d, d + 1}` for the current min distance `d`.
  heap_inv : HeapInv heap
  heap_nodup : (heap.toList.map Prod.snd).Nodup
  heap_spread : ∀ x ∈ heap.toList, ∀ y ∈ heap.toList, x.1 ≤ y.1 + 1
  -- Every entry `(d, u)` in `heap` is stored in `paths` with walk length `d + 1`.
  heap_in_paths : ∀ x ∈ heap.toList, ∃ rev, paths.get? x.2 = some rev ∧ rev.length = x.1 + 1
  -- Every stored path in `paths` is a valid reversed walk from `src` to `u`.
  paths_walk : ∀ u rev, paths.get? u = some rev → Walk g src u rev.reverse
  -- Every stored path is optimal (`Minimum`).
  paths_min : ∀ u rev, paths.get? u = some rev → Minimum g src u (rev.length - 1)
  -- Every node already popped (in `paths`, not in `heap`) has all its neighbors in `paths`,
  -- and its distance is ≤ every distance currently in `heap`.
  closed : ∀ u rev, paths.get? u = some rev → u ∉ heap.toList.map Prod.snd →
    (∀ v ∈ adj.getD u [], v ∈ paths) ∧ (∀ x ∈ heap.toList, rev.length - 1 ≤ x.1)
  -- Every node in `paths` other than `src` (and `src` if `src ∈ adj`) is a key of `adj`,
  -- and `paths.size = popped + heap.size`.
  size_eq : paths.size = popped + heap.size
  keys_in_adj : ∀ u, u ∈ paths → u = src ∨ u ∈ adj

/-- Helper: the target of any walk `Walk g s t path` is `< g.size`. -/
theorem walk_target_lt {g : ShortestSpec.Graph} {s t : Nat} {path : List Nat}
    (h : Walk g s t path) : t < g.size := by
  induction h with
  | single hu => exact hu
  | step _ _ _ ih => exact ih

/-- Helper: every walk `Walk g s t path` has length ≥ 1. -/
theorem walk_length_pos {g : ShortestSpec.Graph} {s t : Nat} {path : List Nat}
    (h : Walk g s t path) : 1 ≤ path.length := by
  cases h <;> simp

/-- Helper: if `Walk g s u p` and `g.Edge u v` and `v < g.size`, then `Walk g s v (p ++ [v])`. -/
theorem walk_append_edge {g : ShortestSpec.Graph} {s u v : Nat} {p : List Nat}
    (hw : Walk g s u p) (he : g.Edge u v) (hv : v < g.size) :
    Walk g s v (p ++ [v]) := by
  induction hw with
  | single hu => exact .step hu he (.single hv)
  | step hu huv _ ih => exact .step hu huv (ih he)

/-- Helper: `Minimum g s u d` propagates across one graph edge to a neighbor not yet discovered
when all vertices at distance `< d` have already been expanded. -/
private theorem min_of_closed {g : ShortestSpec.Graph} {adj : Std.HashMap Nat (List Nat)}
    {src : Nat} {paths : Std.HashMap Nat (List Nat)} {heap : Array (Nat × Nat)} {d : Nat}
    (hAdj : ∀ u < g.size, ∀ v, v ∈ adj.getD u [] ↔ g.Edge u v ∧ v < g.size)
    (hPathsMin : ∀ u rev, paths.get? u = some rev → Minimum g src u (rev.length - 1))
    (hClosed : ∀ u rev, paths.get? u = some rev → u ∉ heap.toList.map Prod.snd →
      (∀ v ∈ adj.getD u [], v ∈ paths) ∧ (∀ x ∈ heap.toList, rev.length - 1 ≤ x.1))
    (hHeapMin : ∀ x ∈ heap.toList, d ≤ x.1)
    (hHeapPaths : ∀ x ∈ heap.toList, ∃ rev, paths.get? x.2 = some rev ∧ rev.length = x.1 + 1)
    (hSrc : src ∈ paths)
    {v : Nat} (hvNot : v ∉ paths) :
    Minimum g src v (d + 1) := by
  -- Any walk from `src` (in `paths`) to `v` (not in `paths`) must cross a boundary edge `x → y`
  -- with `x ∈ paths` and `y ∉ paths`. Because `x` cannot be closed (else `y ∈ paths`), `x` must
  -- lie in `heap`, so its minimum distance is ≥ `d`, hence any walk to `v` has ≥ `d + 1` hops.
  have hCross : ∀ (s t : Nat) (p : List Nat), Walk g s t p → s ∈ paths → t ∉ paths →
      ∃ x y p1, x ∈ paths ∧ y ∉ paths ∧ g.Edge x y ∧ x < g.size ∧ y < g.size ∧
        Walk g s x p1 ∧ p.length ≥ p1.length + 1 := by
    intro s t p hw
    induction hw with
    | single _ => intro hs ht; exact absurd hs ht
    | @step a b t tail ha hab hRest ih =>
      intro haIn htNot
      by_cases hbIn : b ∈ paths
      · obtain ⟨x, y, p1, hx, hy, hxy, hxLt, hyLt, hW1, hLen⟩ := ih hbIn htNot
        exact ⟨x, y, a :: p1, hx, hy, hxy, hxLt, hyLt, .step ha hab hW1, by simp; omega⟩
      · have hbLt : b < g.size := by cases hRest <;> assumption
        exact ⟨a, b, [a], haIn, hbIn, hab, ha, hbLt, .single ha, by
          have := walk_length_pos hRest; simp; omega⟩
  intro p hw
  obtain ⟨x, y, p1, hxIn, hyNot, hxy, hxLt, hyLt, hW1, hLen⟩ := hCross src v p hw hSrc hvNot
  obtain ⟨revX, hRevX⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? paths x).mp hxIn)
  by_cases hxHeap : x ∈ heap.toList.map Prod.snd
  · obtain ⟨pair, hPairIn, rfl⟩ := List.mem_map.mp hxHeap
    obtain ⟨rev', hRev', hLenRev'⟩ := hHeapPaths pair hPairIn
    have hDLe : d ≤ pair.1 := hHeapMin pair hPairIn
    have hMinP1 : rev'.length - 1 ≤ p1.length - 1 := hPathsMin pair.2 rev' hRev' p1 hW1
    have hP1Pos := walk_length_pos hW1
    omega
  · have hAll := (hClosed x revX hRevX hxHeap).1
    have hyInAdj : y ∈ adj.getD x [] := (hAdj x hxLt y).mpr ⟨hxy, hyLt⟩
    exact absurd (hAll y hyInAdj) hyNot

/-- Neighbor-expansion inner loop of `shortestPaths` preserves `BfsSearchInv` with popped count
incremented by 1. -/
private theorem shortestPaths_expand {g : ShortestSpec.Graph} {adj : Std.HashMap Nat (List Nat)}
    {src u d : Nat} {path : List Nat}
    (hAdj : ∀ x < g.size, ∀ v, v ∈ adj.getD x [] ↔ g.Edge x v ∧ v < g.size)
    (hSymm : ∀ x v, v ∈ adj.getD x [] → v ∈ adj)
    (huLt : u < g.size)
    (hPathWalk : Walk g src u path.reverse)
    (hPathLen : path.length = d + 1)
    (hPaths0 : Std.HashMap Nat (List Nat)) (hHeap0 : Array (Nat × Nat)) (popped : Nat)
    (hSrcIn : src ∈ hPaths0)
    (hUIn : hPaths0.get? u = some path)
    (hUNotHeap : u ∉ hHeap0.toList.map Prod.snd)
    -- `hHeap0` is the heap right after popping `(d, u)`:
    (hHeapInv : HeapInv hHeap0)
    (hHeapNd : (hHeap0.toList.map Prod.snd).Nodup)
    (hHeapBounds : ∀ x ∈ hHeap0.toList, d ≤ x.1 ∧ x.1 ≤ d + 1)
    (hHeapPaths : ∀ x ∈ hHeap0.toList, ∃ rev, hPaths0.get? x.2 = some rev ∧ rev.length = x.1 + 1)
    (hPathsWalk : ∀ w rev, hPaths0.get? w = some rev → Walk g src w rev.reverse)
    (hPathsMin : ∀ w rev, hPaths0.get? w = some rev → Minimum g src w (rev.length - 1))
    (hClosedOther : ∀ w rev, w ≠ u → hPaths0.get? w = some rev → w ∉ hHeap0.toList.map Prod.snd →
      (∀ v ∈ adj.getD w [], v ∈ hPaths0) ∧ (∀ x ∈ hHeap0.toList, rev.length - 1 ≤ x.1) ∧
      rev.length - 1 ≤ d)
    (hSizeEq : hPaths0.size = popped + 1 + hHeap0.size)
    (hKeysAdj : ∀ w, w ∈ hPaths0 → w = src ∨ w ∈ adj)
    (vs : List Nat) (hVsSub : ∀ v ∈ vs, v ∈ adj.getD u []) :
    let res := (forIn vs (hPaths0, hHeap0) (fun v st =>
      if !st.1.contains v then
        pure (.yield (st.1.insert v (v :: path), st.2.push (d + 1, v)))
      else pure (.yield st)) : Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
    -- Every neighbor in `vs` is now in `res.1`, and `res` satisfies all search invariants:
    (∀ v ∈ vs, v ∈ res.1) ∧
    (∀ w rev, hPaths0.get? w = some rev → res.1.get? w = some rev) ∧
    (∀ x ∈ hHeap0.toList, x ∈ res.2.toList) ∧
    HeapInv res.2 ∧
    (res.2.toList.map Prod.snd).Nodup ∧
    (∀ x ∈ res.2.toList, d ≤ x.1 ∧ x.1 ≤ d + 1) ∧
    (∀ x ∈ res.2.toList, ∃ rev, res.1.get? x.2 = some rev ∧ rev.length = x.1 + 1) ∧
    (∀ w rev, res.1.get? w = some rev → Walk g src w rev.reverse) ∧
    (∀ w rev, res.1.get? w = some rev → Minimum g src w (rev.length - 1)) ∧
    (∀ w rev, w ≠ u → res.1.get? w = some rev → w ∉ res.2.toList.map Prod.snd →
      (∀ v ∈ adj.getD w [], v ∈ res.1) ∧ (∀ x ∈ res.2.toList, rev.length - 1 ≤ x.1) ∧
      rev.length - 1 ≤ d) ∧
    res.1.size = popped + 1 + res.2.size ∧
    (∀ w, w ∈ res.1 → w = src ∨ w ∈ adj) ∧
    u ∉ res.2.toList.map Prod.snd := by
  induction vs generalizing hPaths0 hHeap0 with
  | nil =>
    exact ⟨by simp, fun _ _ h => h, fun _ h => h, hHeapInv, hHeapNd, hHeapBounds, hHeapPaths,
      hPathsWalk, hPathsMin, hClosedOther, hSizeEq, hKeysAdj, hUNotHeap⟩
  | cons v vs ih =>
    rw [List.forIn_cons]
    have hvAdj : v ∈ adj.getD u [] := hVsSub v List.mem_cons_self
    have hvEdge : g.Edge u v ∧ v < g.size := (hAdj u huLt v).mp hvAdj
    by_cases hvIn : hPaths0.contains v
    · simp only [hvIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        ih hPaths0 hHeap0 hSrcIn hUIn hUNotHeap hHeapInv hHeapNd hHeapBounds hHeapPaths
          hPathsWalk hPathsMin hClosedOther hSizeEq hKeysAdj (fun w hw => hVsSub w (List.mem_cons_of_mem v hw))
      refine ⟨fun w hw => ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · obtain ⟨revV, hRevV⟩ := Option.isSome_iff_exists.mp
          (by rw [← hm_contains_iff_isSome hPaths0 w]; exact hvIn)
        exact (hm_mem_iff_isSome_get? _ w).mpr (by rw [h2 w revV hRevV]; rfl)
      · exact h1 w hw'
    · simp only [hvIn, Bool.not_false, ↓reduceIte, pure_bind]
      have hvNotMem : v ∉ hPaths0 := fun h => hvIn (Std.HashMap.contains_iff_mem.mpr h)
      have hvNone : hPaths0.get? v = none := by
        cases hG : hPaths0.get? v with
        | none => rfl
        | some _ => exact absurd ((hm_mem_iff_isSome_get? hPaths0 v).mpr (by rw [hG]; rfl)) hvNotMem
      have hvNeU : v ≠ u := fun h => by
        subst h; exact hvNotMem ((hm_mem_iff_isSome_get? hPaths0 v).mpr (by rw [hUIn]; rfl))
      have hvNotHeap : v ∉ hHeap0.toList.map Prod.snd := by
        intro hM
        obtain ⟨pair, hPair, rfl⟩ := List.mem_map.mp hM
        obtain ⟨rev', hRev', _⟩ := hHeapPaths pair hPair
        exact hvNotMem ((hm_mem_iff_isSome_get? hPaths0 pair.2).mpr (by rw [hRev']; rfl))
      -- Compute `Minimum g src v (d + 1)` using `min_of_closed` with `u` temporarily included in
      -- the frontier `(d, u) :: hHeap0` (since `u` is currently being expanded at distance `d`!).
      have hvMin : Minimum g src v (d + 1) := by
        let bigHeap := hHeap0.push (d, u)
        have hBigMin : ∀ x ∈ bigHeap.toList, d ≤ x.1 := by
          intro x hx
          simp only [bigHeap, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact (hHeapBounds x hx').1
          · exact Nat.le_refl d
        have hBigPaths : ∀ x ∈ bigHeap.toList, ∃ rev, hPaths0.get? x.2 = some rev ∧ rev.length = x.1 + 1 := by
          intro x hx
          simp only [bigHeap, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact hHeapPaths x hx'
          · exact ⟨path, hUIn, hPathLen⟩
        have hBigClosed : ∀ w rev, hPaths0.get? w = some rev → w ∉ bigHeap.toList.map Prod.snd →
            (∀ y ∈ adj.getD w [], y ∈ hPaths0) ∧ (∀ x ∈ bigHeap.toList, rev.length - 1 ≤ x.1) := by
          intro w rev hG hNotBig
          have hWNeU : w ≠ u := by
            intro hEq; subst hEq; apply hNotBig
            exact List.mem_map.mpr ⟨(d, w), by simp [bigHeap], rfl⟩
          have hWNot0 : w ∉ hHeap0.toList.map Prod.snd := by
            intro hIn; apply hNotBig
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hIn
            exact List.mem_map.mpr ⟨x, by simp [bigHeap, hx], rfl⟩
          obtain ⟨hAll, hLe0, hLeD⟩ := hClosedOther w rev hWNeU hG hWNot0
          refine ⟨hAll, fun x hx => ?_⟩
          simp only [bigHeap, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact hLe0 x hx'
          · exact hLeD
        exact min_of_closed hAdj hPathsMin hBigClosed hBigMin hBigPaths hSrcIn hvNotMem
      set p1 := hPaths0.insert v (v :: path)
      set h1Arr := hHeap0.push (d + 1, v)
      have hSrc1 : src ∈ p1 := Std.HashMap.mem_insert.mpr (Or.inr hSrcIn)
      have hU1 : p1.get? u = some path := by
        rw [hm_get?_insert, beq_false_of_ne hvNeU]; simp; exact hUIn
      have hUNot1 : u ∉ h1Arr.toList.map Prod.snd := by
        simp only [h1Arr, Array.toList_push, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton, not_or]
        exact ⟨hUNotHeap, Ne.symm hvNeU⟩
      have hHeapInv1 : HeapInv h1Arr := heapInv_push_ge hHeapInv (d + 1, v) (fun i hi => by
        have hMem : hHeap0[i]! ∈ hHeap0.toList := by
          rw [getElem!_pos hHeap0 i hi]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
        exact (hHeapBounds _ hMem).2)
      have hHeapNd1 : (h1Arr.toList.map Prod.snd).Nodup := by
        simp only [h1Arr, Array.toList_push, List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hHeapNd, by simp, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; intro hEq; subst hEq; exact hvNotHeap ha⟩
      have hHeapBounds1 : ∀ x ∈ h1Arr.toList, d ≤ x.1 ∧ x.1 ≤ d + 1 := by
        intro x hx
        simp only [h1Arr, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hHeapBounds x hx'
        · omega
      have hHeapPaths1 : ∀ x ∈ h1Arr.toList, ∃ rev, p1.get? x.2 = some rev ∧ rev.length = x.1 + 1 := by
        intro x hx
        simp only [h1Arr, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · obtain ⟨rev, hRev, hLen⟩ := hHeapPaths x hx'
          have hNe : v ≠ x.2 := fun h => by
            subst h; exact hvNotHeap (List.mem_map.mpr ⟨x, hx', rfl⟩)
          exact ⟨rev, by rw [hm_get?_insert, beq_false_of_ne hNe]; simp; exact hRev, hLen⟩
        · exact ⟨v :: path, by rw [hm_get?_insert]; simp, by simp [hPathLen]⟩
      have hPathsWalk1 : ∀ w rev, p1.get? w = some rev → Walk g src w rev.reverse := by
        intro w rev hG
        rw [hm_get?_insert] at hG
        by_cases hEq : v == w
        · have : v = w := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
          subst hG
          rw [List.reverse_cons]
          exact walk_append_edge hPathWalk hvEdge.1 hvEdge.2
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hG
          exact hPathsWalk w rev hG
      have hPathsMin1 : ∀ w rev, p1.get? w = some rev → Minimum g src w (rev.length - 1) := by
        intro w rev hG
        rw [hm_get?_insert] at hG
        by_cases hEq : v == w
        · have : v = w := beq_iff_eq.mp hEq
          subst this
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
          subst hG
          simpa [hPathLen] using hvMin
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hG
          exact hPathsMin w rev hG
      have hClosed1 : ∀ w rev, w ≠ u → p1.get? w = some rev → w ∉ h1Arr.toList.map Prod.snd →
          (∀ y ∈ adj.getD w [], y ∈ p1) ∧ (∀ x ∈ h1Arr.toList, rev.length - 1 ≤ x.1) ∧
          rev.length - 1 ≤ d := by
        intro w rev hWNeU hG hNot1
        have hWNeV : v ≠ w := fun h => by
          subst h; apply hNot1
          exact List.mem_map.mpr ⟨(d + 1, v), by simp [h1Arr], rfl⟩
        rw [hm_get?_insert, beq_false_of_ne hWNeV] at hG
        simp only [Bool.false_eq_true, ↓reduceIte] at hG
        have hNot0 : w ∉ hHeap0.toList.map Prod.snd := fun hIn => by
          apply hNot1
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hIn
          exact List.mem_map.mpr ⟨x, by simp [h1Arr, hx], rfl⟩
        obtain ⟨hAll, hLe0, hLeD⟩ := hClosedOther w rev hWNeU hG hNot0
        refine ⟨fun y hy => Std.HashMap.mem_insert.mpr (Or.inr (hAll y hy)), fun x hx => ?_, hLeD⟩
        simp only [h1Arr, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hLe0 x hx'
        · omega
      have hSize1 : p1.size = popped + 1 + h1Arr.size := by
        rw [Std.HashMap.size_insert, Array.size_push]
        simp [hvNotMem]
        omega
      have hKeys1 : ∀ w, w ∈ p1 → w = src ∨ w ∈ adj := by
        intro w hw
        rw [Std.HashMap.mem_insert, beq_iff_eq] at hw
        rcases hw with rfl | hOld
        · exact Or.inr (hSymm u v hvAdj)
        · exact hKeysAdj w hOld
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
        ih p1 h1Arr hSrc1 hU1 hUNot1 hHeapInv1 hHeapNd1 hHeapBounds1 hHeapPaths1
          hPathsWalk1 hPathsMin1 hClosed1 hSize1 hKeys1 (fun w hw => hVsSub w (List.mem_cons_of_mem v hw))
      refine ⟨fun w hw => ?_, fun w rev hG => ?_, fun x hx => r3 x (by simp [h1Arr, hx]),
        r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact (hm_mem_iff_isSome_get? _ w).mpr (by
            rw [r2 w (w :: path) (by rw [hm_get?_insert]; simp)]; rfl)
        · exact r1 w hw'
      · apply r2 w rev
        have hNe : v ≠ w := fun h => by
          subst h; rw [hvNone] at hG; cases hG
        rw [hm_get?_insert, beq_false_of_ne hNe]; simp; exact hG

/-- Exact soundness and completeness of LeanGuard's binary-heap `shortestPaths` against
`ShortestSpec.Shortest`, `ShortestSpec.Disconnected`, and `ShortestSpec.Answer`. -/
theorem shortestPaths_spec (g : ShortestSpec.Graph) (adj : Std.HashMap Nat (List Nat)) (src : Nat)
    (hSrc : src < g.size)
    (hAdj : ∀ u < g.size, ∀ v, v ∈ adj.getD u [] ↔ g.Edge u v ∧ v < g.size)
    (hSymm : ∀ u v, v ∈ adj.getD u [] → v ∈ adj) :
    let paths := shortestPaths adj src
    (∀ dst rev, paths.get? dst = some rev →
      Shortest g src dst rev.reverse ∧ Shortest g dst src rev) ∧
    (∀ dst < g.size, paths.get? dst = none ↔ Disconnected g src dst) ∧
    (∀ dst < g.size, Answer g src dst ((paths.get? dst).map List.reverse)) := by
  -- Outer loop body matching `shortestPaths`.
  let stepFn : Nat → (Std.HashMap Nat (List Nat) × Array (Nat × Nat)) →
      Id (ForInStep (Std.HashMap Nat (List Nat) × Array (Nat × Nat))) :=
    fun _ st =>
      let paths := st.1; let heap := st.2
      if heap.isEmpty then pure (.done (paths, heap))
      else
        let (d, u) := heap[0]!
        let heap := popNearest heap
        let path := paths[u]!
        let (paths, heap) := (forIn (adj.getD u []) (paths, heap) (fun v st2 =>
          if !st2.1.contains v then
            pure (.yield (st2.1.insert v (v :: path), st2.2.push (d + 1, v)))
          else pure (.yield st2)) : Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
        pure (.yield (paths, heap))
  have hInitInv : BfsSearchInv g adj src ((∅ : Std.HashMap Nat (List Nat)).insert src [src])
      #[(0, src)] 0 := by
    refine
      { heap_inv := fun k hk hLt => by simp at hLt; omega
        heap_nodup := by simp
        heap_spread := by simp
        heap_in_paths := by
          intro x hx; simp at hx; subst hx
          exact ⟨[src], by rw [hm_get?_insert]; simp, rfl⟩
        paths_walk := by
          intro u rev hG
          rw [hm_get?_insert] at hG
          by_cases hEq : src == u
          · have : src = u := beq_iff_eq.mp hEq
            subst this; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
            subst hG; exact .single hSrc
          · simp [hEq, Std.HashMap.get?_eq_getElem?] at hG
        paths_min := by
          intro u rev hG
          rw [hm_get?_insert] at hG
          by_cases hEq : src == u
          · have : src = u := beq_iff_eq.mp hEq
            subst this; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hG
            subst hG; intro p _; simp only [List.length_singleton]; omega
          · simp [hEq, Std.HashMap.get?_eq_getElem?] at hG
        closed := by
          intro u rev hG hNot
          rw [hm_get?_insert] at hG
          by_cases hEq : src == u
          · have : src = u := beq_iff_eq.mp hEq
            subst this; simp at hNot
          · simp [hEq, Std.HashMap.get?_eq_getElem?] at hG
        size_eq := by simp [Std.HashMap.size_insert]
        keys_in_adj := by
          intro u hu
          rw [Std.HashMap.mem_insert, beq_iff_eq] at hu
          rcases hu with rfl | hE
          · exact Or.inl rfl
          · simp at hE }
  -- Prove loop preserves `BfsSearchInv` and increases `popped` on every non-empty iteration.
  have hLoop : ∀ (n k popped : Nat) (paths : Std.HashMap Nat (List Nat)) (heap : Array (Nat × Nat)),
      BfsSearchInv g adj src paths heap popped →
      src ∈ paths →
      let res := (forIn (List.range' k n) (paths, heap) stepFn :
        Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
      ∃ popped', BfsSearchInv g adj src res.1 res.2 popped' ∧ src ∈ res.1 ∧
        (res.2.isEmpty = true ∨ popped' = popped + n) := by
    intro n
    induction n with
    | zero =>
      intro k popped paths heap inv hSrcIn
      exact ⟨popped, inv, hSrcIn, Or.inr (by omega)⟩
    | succ n ih =>
      intro k popped paths heap inv hSrcIn
      rw [List.range'_succ, List.forIn_cons]
      dsimp only [stepFn]
      by_cases hEmp : heap.isEmpty
      · simp only [hEmp, ↓reduceIte, pure_bind]
        exact ⟨popped, inv, hSrcIn, Or.inl hEmp⟩
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
        have hPos : 0 < heap.size := by
          by_contra hLe
          have : heap.size = 0 := by omega
          exact hEmp (Array.isEmpty_iff_size_eq_zero.mpr this)
        set d := heap[0]!.1
        set u := heap[0]!.2
        have hTopMem : (d, u) ∈ heap.toList := by
          have h0 : heap[0]! = (d, u) := rfl
          rw [← h0, getElem!_pos heap 0 hPos]
          exact Array.mem_toList_iff.mpr (Array.getElem_mem hPos)
        obtain ⟨path, hPathG, hPathLen⟩ := inv.heap_in_paths (d, u) hTopMem
        have hPathBang : paths[u]! = path := hm_getElem!_eq paths u path hPathG
        have hPathWalk : Walk g src u path.reverse := inv.paths_walk u path hPathG
        have huLt : u < g.size := walk_target_lt hPathWalk
        obtain ⟨hPopSz, hPopInv, hPopPerm⟩ := popNearest_spec hPos inv.heap_inv
        have hHeapCons : heap.toList = (d, u) :: heap.toList.tail := by
          cases hL : heap.toList with
          | nil =>
            have : heap.size = 0 := by rw [Array.size_eq_length_toList, hL]; rfl
            omega
          | cons x xs =>
            have hx : heap[0]! = x := by rw [← Array.getElem!_toList, hL]; rfl
            have : (d, u) = x := hx
            simp [this]
        have hPopNd : ((popNearest heap).toList.map Prod.snd).Nodup := by
          have hNdAll := inv.heap_nodup
          rw [hHeapCons, List.map_cons, List.nodup_cons] at hNdAll
          exact hNdAll.2.perm (hPopPerm.map Prod.snd).symm
        have hUNotPop : u ∉ (popNearest heap).toList.map Prod.snd := by
          have hNdAll := inv.heap_nodup
          rw [hHeapCons, List.map_cons, List.nodup_cons] at hNdAll
          intro hIn
          exact hNdAll.1 ((hPopPerm.map Prod.snd).mem_iff.mp hIn)
        have hPopBounds : ∀ x ∈ (popNearest heap).toList, d ≤ x.1 ∧ x.1 ≤ d + 1 := by
          intro x hx
          have hxTail : x ∈ heap.toList.tail := hPopPerm.mem_iff.mp hx
          have hxHeap : x ∈ heap.toList := by rw [hHeapCons]; exact List.mem_cons_of_mem _ hxTail
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxHeap
          have hi' : i < heap.size := by simpa using hi
          have hMin : d ≤ heap[i]!.1 := heapInv_min inv.heap_inv i hi'
          have hEqI : heap[i]! = heap.toList[i] := by
            rw [← Array.getElem!_toList, getElem!_pos heap.toList i hi]
          rw [hEqI] at hMin
          exact ⟨hMin, inv.heap_spread heap.toList[i] hxHeap (d, u) hTopMem⟩
        have hPopPaths : ∀ x ∈ (popNearest heap).toList,
            ∃ rev, paths.get? x.2 = some rev ∧ rev.length = x.1 + 1 :=
          fun x hx => inv.heap_in_paths x (by rw [hHeapCons]; exact List.mem_cons_of_mem _ (hPopPerm.mem_iff.mp hx))
        have hClosedOther : ∀ w rev, w ≠ u → paths.get? w = some rev →
            w ∉ (popNearest heap).toList.map Prod.snd →
            (∀ v ∈ adj.getD w [], v ∈ paths) ∧
            (∀ x ∈ (popNearest heap).toList, rev.length - 1 ≤ x.1) ∧ rev.length - 1 ≤ d := by
          intro w rev hWNeU hG hNotPop
          have hNotHeap : w ∉ heap.toList.map Prod.snd := by
            rw [hHeapCons, List.map_cons, List.mem_cons, not_or]
            exact ⟨hWNeU, fun h => hNotPop ((hPopPerm.map Prod.snd).mem_iff.mpr h)⟩
          obtain ⟨hAll, hLeHeap⟩ := inv.closed w rev hG hNotHeap
          refine ⟨hAll, fun x hx => hLeHeap x (by rw [hHeapCons]; exact List.mem_cons_of_mem _ (hPopPerm.mem_iff.mp hx)),
            hLeHeap (d, u) hTopMem⟩
        have hPopSizeEq : paths.size = popped + 1 + (popNearest heap).size := by
          rw [hPopSz, inv.size_eq]; omega
        obtain ⟨eAllU, ePres, _, eHeapInv, eHeapNd, eHeapBounds, eHeapPaths, eWalk, eMin,
            eClosedOther, eSizeEq, eKeysAdj, eUNot⟩ :=
          shortestPaths_expand hAdj hSymm huLt hPathWalk hPathLen paths (popNearest heap) popped
            hSrcIn hPathG hUNotPop hPopInv hPopNd hPopBounds hPopPaths inv.paths_walk inv.paths_min
            hClosedOther hPopSizeEq inv.keys_in_adj (adj.getD u []) (fun _ h => h)
        rw [hPathBang]
        set mid := (forIn (adj.getD u []) (paths, popNearest heap) (fun v st2 =>
          if !st2.1.contains v then
            pure (.yield (st2.1.insert v (v :: path), st2.2.push (d + 1, v)))
          else pure (.yield st2)) : Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
        have hMidInv : BfsSearchInv g adj src mid.1 mid.2 (popped + 1) :=
          { heap_inv := eHeapInv
            heap_nodup := eHeapNd
            heap_spread := fun x hx y hy => by
              have := eHeapBounds x hx; have := eHeapBounds y hy; omega
            heap_in_paths := eHeapPaths
            paths_walk := eWalk
            paths_min := eMin
            closed := fun w rev hG hNot => by
              by_cases hW : w = u
              · subst hW
                have hRevEq : rev = path := by
                  have h1 := ePres u path hPathG
                  rw [h1, Option.some.injEq] at hG; exact hG.symm
                subst hRevEq
                refine ⟨eAllU, fun x hx => ?_⟩
                have := (eHeapBounds x hx).1
                omega
              · obtain ⟨h1, h2, _⟩ := eClosedOther w rev hW hG hNot
                exact ⟨h1, h2⟩
            size_eq := eSizeEq
            keys_in_adj := eKeysAdj }
        have hSrcMid : src ∈ mid.1 := by
          obtain ⟨revS, hRevS⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? paths src).mp hSrcIn)
          exact (hm_mem_iff_isSome_get? mid.1 src).mpr (by rw [ePres src revS hRevS]; rfl)
        obtain ⟨popped', invF, hSrcF, hDone⟩ := ih (k + 1) (popped + 1) mid.1 mid.2 hMidInv hSrcMid
        exact ⟨popped', invF, hSrcF, by
          rcases hDone with hE | hEq
          · exact Or.inl hE
          · exact Or.inr (by omega)⟩
  -- Run the loop for `adj.size` iterations and conclude `heap` MUST be empty at the end.
  unfold shortestPaths
  dsimp only [Id.run, pure]
  have hRange : (forIn [0:adj.size] (((∅ : Std.HashMap Nat (List Nat)).insert src [src]), #[(0, src)]) stepFn :
      Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat))) =
      (forIn (List.range' 0 adj.size) (((∅ : Std.HashMap Nat (List Nat)).insert src [src]), #[(0, src)]) stepFn :
        Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat))) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [Std.Legacy.Range.size]
  change let res := (forIn [0:adj.size] _ stepFn : Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
    (∀ dst rev, res.1.get? dst = some rev → Shortest g src dst rev.reverse ∧ Shortest g dst src rev) ∧
    (∀ dst < g.size, res.1.get? dst = none ↔ Disconnected g src dst) ∧
    (∀ dst < g.size, Answer g src dst ((res.1.get? dst).map List.reverse))
  rw [hRange]
  set res := (forIn (List.range' 0 adj.size) (((∅ : Std.HashMap Nat (List Nat)).insert src [src]), #[(0, src)]) stepFn :
    Id (Std.HashMap Nat (List Nat) × Array (Nat × Nat)))
  obtain ⟨popped', invF, hSrcF, hEnd⟩ :=
    hLoop adj.size 0 0 _ _ hInitInv (Std.HashMap.mem_insert.mpr (Or.inl (beq_self_eq_true src)))
  -- Show `res.1` is closed under all graph edges (so no walk can leave `res.1`):
  have hClosedAll : ∀ u rev, res.1.get? u = some rev → ∀ v ∈ adj.getD u [], v ∈ res.1 := by
    intro u rev hG v hv
    by_cases hEmp : res.2.isEmpty
    · have hSz0 : res.2.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hEmp
      have hNotHeap : u ∉ res.2.toList.map Prod.snd := by
        have hNil : res.2.toList = [] := List.eq_nil_of_length_eq_zero (by rw [← Array.size_eq_length_toList, hSz0])
        simp [hNil]
      exact (invF.closed u rev hG hNotHeap).1 v hv
    · have hPopEq : popped' = adj.size := by
        rcases hEnd with hE | hEq
        · exact absurd hE hEmp
        · omega
      have hHeapPos : 0 < res.2.size := by
        by_contra hLe; exact hEmp (Array.isEmpty_iff_size_eq_zero.mpr (by omega))
      -- Show `src ∈ adj` would imply `res.1.size ≤ adj.size`, contradicting `popped' + res.2.size > adj.size`.
      -- And if `src ∉ adj`, `res.1.keys.erase src ⊆ adj.keys`, so `res.1.size ≤ adj.size + 1`,
      -- which forces `popped' = adj.size` AND `res.2.size = 1` AND `src` has NO edges (Wait:
      -- if `src ∉ adj`, then `adj.getD src [] = []` so `src` is popped on iteration 0 and `heap`
      -- becomes empty unless `adj.size = 0`! And if `adj.size = 0`, `adj.getD u [] = []`, contradicting `hv`!).
      by_cases hSrcAdj : src ∈ adj
      · have hSub : res.1.keys ⊆ adj.keys := fun w hw => by
          rw [Std.HashMap.mem_keys] at hw ⊢
          rcases invF.keys_in_adj w hw with rfl | hIn
          · exact hSrcAdj
          · exact hIn
        have hLe : popped' + res.2.size ≤ adj.size := by
          have h := nodup_length_le_of_subset (hm_keys_nodup res.1) hSub
          rw [Std.HashMap.length_keys, Std.HashMap.length_keys, invF.size_eq] at h
          exact h
        exact absurd hHeapPos (by rw [hPopEq] at hLe; omega)
      · have hWalk := invF.paths_walk u rev hG
        generalize hRev : rev.reverse = walkP at hWalk
        cases hWalk with
        | single =>
          rw [hm_getD_eq] at hv
          cases hGS : adj.get? src with
          | none => rw [hGS] at hv; simp at hv
          | some _ => exact absurd ((hm_mem_iff_isSome_get? adj src).mpr (by rw [hGS]; rfl)) hSrcAdj
        | step ha hab hRest =>
          rename_i b _
          have hbLt : b < g.size := by
            cases hRest with
            | single hlt => exact hlt
            | step hlt _ _ => exact hlt
          have hIn : b ∈ adj.getD src [] := (hAdj src ha b).mpr ⟨hab, hbLt⟩
          rw [hm_getD_eq] at hIn
          cases hGS : adj.get? src with
          | none => rw [hGS] at hIn; simp at hIn
          | some _ => exact absurd ((hm_mem_iff_isSome_get? adj src).mpr (by rw [hGS]; rfl)) hSrcAdj
  have hSound : ∀ dst rev, res.1.get? dst = some rev →
      Shortest g src dst rev.reverse ∧ Shortest g dst src rev := by
    intro dst rev hG
    have hSh : Shortest g src dst rev.reverse := by
      refine ⟨invF.paths_walk dst rev hG, ?_⟩
      simpa [List.length_reverse] using invF.paths_min dst rev hG
    have hRev := ShortestSpec.Shortest.reverse hSh
    rw [List.reverse_reverse] at hRev
    exact ⟨hSh, hRev⟩
  have hComp : ∀ dst < g.size, res.1.get? dst = none ↔ Disconnected g src dst := by
    intro dst hDst
    constructor
    · intro hNone p hw
      have hDstNot : dst ∉ res.1 := fun h => by
        have := (hm_mem_iff_isSome_get? res.1 dst).mp h
        rw [hNone] at this; simp at this
      have hReach : ∀ s t q, Walk g s t q → s ∈ res.1 → t ∈ res.1 := by
        intro s t q hq
        induction hq with
        | single _ => exact id
        | step ha hab hRest ih =>
          rename_i a b _ _
          intro haIn
          obtain ⟨revA, hRevA⟩ := Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? res.1 a).mp haIn)
          have hbLt : b < g.size := by
            cases hRest with
            | single hlt => exact hlt
            | step hlt _ _ => exact hlt
          exact ih (hClosedAll a revA hRevA b ((hAdj a ha b).mpr ⟨hab, hbLt⟩))
      exact hDstNot (hReach src dst p hw hSrcF)
    · intro hDisc
      cases hG : res.1.get? dst with
      | none => rfl
      | some rev => exact absurd (hSound dst rev hG).1.1 (hDisc rev.reverse)
  refine ⟨hSound, hComp, fun dst hDst => ?_⟩
  cases hG : res.1.get? dst with
  | none => exact (hComp dst hDst).mp hG
  | some rev => exact (hSound dst rev hG).1

/-! ## 6. ShortestPath `verifyFabric`, `computeFlowRoutes`, and `checkRows` bridges -/

/-- The undirected switch graph of a `shortest_path` manifest with `count` switches. -/
def graphOf (m : Manifest) (count : Nat) : ShortestSpec.Graph :=
  { size := count
    links := m.links.filterMap fun l =>
      match l.src, l.dst with
      | .switch u, .switch v => some (u, v)
      | _, _ => none }

/-- Untagged switch-link predicate (exact domain matching `ShortestSpec.Graph`, excluding torus
tagged ports `≥ 2^32`). -/
def UntaggedSwitchLinks (m : Manifest) (count : Nat) : Prop :=
  ∀ l ∈ m.links, match l.src, l.dst with
    | .switch u, .switch v => u < count ∧ v < count
    | _, _ => True

/-- The expected directed endpoint edges of an untagged `shortest_path` manifest. -/
def shortestEdge (m : Manifest) (count : Nat) (u v : Endpoint) : Prop :=
  (∃ h ∈ m.hosts, (u = .host h.hostId ∧ v = .switch h.switchId) ∨
    (u = .switch h.switchId ∧ v = .host h.hostId)) ∨
  (∃ a b, u = .switch a ∧ v = .switch b ∧ (graphOf m count).Edge a b)

private theorem verifyShortestHosts_spec (hs : List HostDecl) (count : Nat) :
    (forIn hs PUnit.unit (fun h _ => do
      LeanGuard.Shared.require h.line (h.switchId < count) s!"unknown attachment switch {h.switchId}"
      pure (.yield PUnit.unit)) : Except String PUnit) = .ok PUnit.unit ↔
    ∀ h ∈ hs, h.switchId < count := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    rw [List.forIn_cons, bind_assoc, require_bind_ok_iff, pure_bind, ih]
    simp

private theorem verifyShortestLinks_spec (ls : List LinkDecl) (count : Nat)
    (init : Std.HashSet (Endpoint × Endpoint)) :
    (∀ out, (forIn ls init (fun l ee =>
      match (l.src, l.dst) with
      | (Endpoint.switch u, Endpoint.switch v) => do
        LeanGuard.Shared.require l.line (u % 2 ^ 32 < count && v % 2 ^ 32 < count)
          "switch outside declared graph"
        pure (.yield ((ee.insert (l.src, l.dst)).insert (l.dst, l.src)))
      | _ => pure (.yield ee)) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out →
      (∀ l ∈ ls, match l.src, l.dst with
        | .switch u, .switch v => u % 2 ^ 32 < count ∧ v % 2 ^ 32 < count
        | _, _ => True) ∧
      (∀ uv, uv ∈ out ↔ uv ∈ init ∨
        ∃ l ∈ ls, ∃ a b, l.src = .switch a ∧ l.dst = .switch b ∧
          (uv = (.switch a, .switch b) ∨ uv = (.switch b, .switch a)))) ∧
    ((∀ l ∈ ls, match l.src, l.dst with
        | .switch u, .switch v => u % 2 ^ 32 < count ∧ v % 2 ^ 32 < count
        | _, _ => True) →
      ∃ out, (forIn ls init (fun l ee =>
        match (l.src, l.dst) with
        | (Endpoint.switch u, Endpoint.switch v) => do
          LeanGuard.Shared.require l.line (u % 2 ^ 32 < count && v % 2 ^ 32 < count)
            "switch outside declared graph"
          pure (.yield ((ee.insert (l.src, l.dst)).insert (l.dst, l.src)))
        | _ => pure (.yield ee)) : Except String (Std.HashSet (Endpoint × Endpoint))) = .ok out) := by
  induction ls generalizing init with
  | nil =>
    exact ⟨fun out hOk => by
      simp only [List.forIn_nil, except_pure, Except.ok.injEq] at hOk
      subst hOk; exact ⟨by simp, by simp⟩,
      fun _ => ⟨init, rfl⟩⟩
  | cons l ls ih =>
    constructor
    · intro out hOk
      rw [List.forIn_cons] at hOk
      cases hS : l.src <;> cases hD : l.dst
      · simp only [hS, hD, pure_bind] at hOk
        obtain ⟨hBound, hMem⟩ := (ih init).1 out hOk
        refine ⟨fun l' hl' => ?_, fun uv => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · simp [hS, hD]
          · exact hBound l' hl''
        · rw [hMem uv]
          constructor
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', a, b, hs', hd', hEq⟩
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · rcases List.mem_cons.mp hl' with rfl | hl''
              · rw [hS] at hs'; cases hs'
              · exact Or.inr ⟨l', hl'', a, b, hs', hd', hEq⟩
      · simp only [hS, hD, pure_bind] at hOk
        obtain ⟨hBound, hMem⟩ := (ih init).1 out hOk
        refine ⟨fun l' hl' => ?_, fun uv => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · simp [hS, hD]
          · exact hBound l' hl''
        · rw [hMem uv]
          constructor
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', a, b, hs', hd', hEq⟩
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · rcases List.mem_cons.mp hl' with rfl | hl''
              · rw [hS] at hs'; cases hs'
              · exact Or.inr ⟨l', hl'', a, b, hs', hd', hEq⟩
      · simp only [hS, hD, pure_bind] at hOk
        obtain ⟨hBound, hMem⟩ := (ih init).1 out hOk
        refine ⟨fun l' hl' => ?_, fun uv => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · simp [hS, hD]
          · exact hBound l' hl''
        · rw [hMem uv]
          constructor
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', a, b, hs', hd', hEq⟩
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl hI
            · rcases List.mem_cons.mp hl' with rfl | hl''
              · rw [hD] at hd'; cases hd'
              · exact Or.inr ⟨l', hl'', a, b, hs', hd', hEq⟩
      · simp only [hS, hD, bind_assoc, require_bind_ok_iff, pure_bind, Bool.and_eq_true,
          decide_eq_true_eq] at hOk
        obtain ⟨⟨hU, hV⟩, hRest⟩ := hOk
        obtain ⟨hBound, hMem⟩ := (ih ((init.insert (.switch _, .switch _)).insert (.switch _, .switch _))).1 out hRest
        refine ⟨fun l' hl' => ?_, fun uv => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hl''
          · simp [hS, hD, hU, hV]
          · exact hBound l' hl''
        · rw [hMem uv, Std.HashSet.mem_insert, Std.HashSet.mem_insert, beq_iff_eq, beq_iff_eq]
          constructor
          · rintro ((rfl | rfl | hI) | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inr ⟨l, List.mem_cons_self, _, _, hS, hD, Or.inr rfl⟩
            · exact Or.inr ⟨l, List.mem_cons_self, _, _, hS, hD, Or.inl rfl⟩
            · exact Or.inl hI
            · exact Or.inr ⟨l', List.mem_cons_of_mem l hl', a, b, hs', hd', hEq⟩
          · rintro (hI | ⟨l', hl', a, b, hs', hd', hEq⟩)
            · exact Or.inl (Or.inr (Or.inr hI))
            · rcases List.mem_cons.mp hl' with rfl | hl''
              · rw [hS] at hs'; cases hs'; rw [hD] at hd'; cases hd'
                rcases hEq with rfl | rfl
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨l', hl'', a, b, hs', hd', hEq⟩
    · intro hAll
      rw [List.forIn_cons]
      have hHead := hAll l List.mem_cons_self
      have hTail : ∀ l' ∈ ls, match l'.src, l'.dst with
          | .switch u, .switch v => u % 2 ^ 32 < count ∧ v % 2 ^ 32 < count
          | _, _ => True := fun l' hl' => hAll l' (List.mem_cons_of_mem l hl')
      cases hS : l.src <;> cases hD : l.dst
      · simp only [pure_bind]; exact (ih init).2 hTail
      · simp only [pure_bind]; exact (ih init).2 hTail
      · simp only [pure_bind]; exact (ih init).2 hTail
      · simp only [hS, hD] at hHead
        simp only [LeanGuard.Shared.require, hHead.1, hHead.2, decide_true,
          Bool.and_self, ↓reduceIte, pure_bind]
        exact (ih _).2 hTail

/-- Soundness of `verifyFabric` for `shortest_path` manifests on untagged switch graphs. -/
theorem verifyFabric_shortestPath_sound (m : Manifest) (count : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hTopo : m.topology = .graph count)
    (hOk : verifyFabric m = .ok fabric) :
    (∀ h ∈ m.hosts, h.switchId < count) ∧
    FabricModel m (shortestEdge m count) fabric := by
  unfold verifyFabric at hOk
  rw [bind_ok_iff] at hOk
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop, hRest⟩ := hOk
  obtain ⟨hNdId, hNdLp, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, reduceCtorEq, false_or,
    Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  rw [hPol, hTopo] at hRest
  rw [bind_ok_iff] at hRest
  obtain ⟨uUnit, hHostCheck, hRest2⟩ := hRest
  cases uUnit
  have hHostSw : ∀ h ∈ m.hosts, h.switchId < count :=
    (verifyShortestHosts_spec m.hosts count).mp hHostCheck
  rw [bind_ok_iff] at hRest2
  obtain ⟨ee, hLinkExp, hRest3⟩ := hRest2
  obtain ⟨_, hEeMem⟩ := (verifyShortestLinks_spec m.links count ee0).1 ee hLinkExp
  rw [bind_ok_iff] at hRest3
  obtain ⟨out, hLinkLoop, hRest4⟩ := hRest3
  by_cases hNe : (out.2.2.1.size != ee.size) = true
  · simp [hNe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRest4
  · have hSz : out.2.2.1.size = ee.size := by simpa using hNe
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, except_pure, Except.ok.injEq] at hRest4
    subst hRest4
    have hEdgeEquiv : ∀ uv, uv ∈ ee ↔ shortestEdge m count uv.1 uv.2 := by
      intro ⟨u, v⟩
      rw [hEeMem (u, v), hEe0 (u, v)]
      simp only [shortestEdge, graphOf, ShortestSpec.Graph.Edge, List.mem_filterMap, Prod.mk.injEq]
      constructor
      · rintro (⟨h, hh, hEq | hEq⟩ | ⟨l, hl, a, b, hs, hd, hEq | hEq⟩)
        · exact Or.inl ⟨h, hh, Or.inl hEq⟩
        · exact Or.inl ⟨h, hh, Or.inr hEq⟩
        · rcases hEq with ⟨rfl, rfl⟩
          exact Or.inr ⟨a, b, rfl, rfl, Or.inl ⟨l, hl, by simp [hs, hd]⟩⟩
        · rcases hEq with ⟨rfl, rfl⟩
          exact Or.inr ⟨b, a, rfl, rfl, Or.inr ⟨l, hl, by simp [hs, hd]⟩⟩
      · rintro (⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, rfl, rfl, ⟨l, hl, hM⟩ | ⟨l, hl, hM⟩⟩)
        · exact Or.inl ⟨h, hh, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨h, hh, Or.inr ⟨rfl, rfl⟩⟩
        · cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM
          obtain ⟨rfl, rfl⟩ := hM
          exact Or.inr ⟨l, hl, _, _, hS, hD, Or.inl ⟨rfl, rfl⟩⟩
        · cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM
          obtain ⟨rfl, rfl⟩ := hM
          exact Or.inr ⟨l, hl, _, _, hS, hD, Or.inr ⟨rfl, rfl⟩⟩
    exact ⟨hHostSw, finish_verifyFabric hNdId hNdLp hHa hHl hLo hEdgeEquiv hLinkLoop hSz⟩

/-- Build the switch-only adjacency map matching `computeFlowRoutes`'s `adj` loop. -/
def switchAdjOf (fwdAdj : Std.HashMap Endpoint (List Endpoint)) : Std.HashMap Nat (List Nat) :=
  Id.run do
    let mut adj : Std.HashMap Nat (List Nat) := ∅
    for (ep, neighbours) in fwdAdj do
      if let .switch u := ep then
        let vs := neighbours.filterMap fun
          | .host _ => none
          | .switch v => some v
        adj := adj.insert u (vs.mergeSort (· ≥ ·))
    return adj

/-- `switchAdjOf fabric.fwdAdj` accurately represents the switch-switch edges of `graphOf m count`. -/
theorem switchAdjOf_spec (m : Manifest) (count : Nat) (fabric : VerifiedFabric)
    (hUntagged : UntaggedSwitchLinks m count)
    (hModel : FabricModel m (shortestEdge m count) fabric) :
    let adj := switchAdjOf fabric.fwdAdj
    let g := graphOf m count
    (∀ u < g.size, ∀ v, v ∈ adj.getD u [] ↔ g.Edge u v ∧ v < g.size) ∧
    (∀ u v, v ∈ adj.getD u [] → v ∈ adj) := by
  -- Helper: folding over distinct `(ep, ns)` pairs from `fabric.fwdAdj.toList`.
  have hFold : ∀ (xs : List (Endpoint × List Endpoint)) (acc : Std.HashMap Nat (List Nat)),
      (xs.map Prod.fst).Nodup →
      (∀ ep ns, (ep, ns) ∈ xs → ∀ a, a ∉ acc ∨ ep ≠ .switch a) →
      let out := xs.foldl (fun (a : Std.HashMap Nat (List Nat)) p =>
        match p.1 with
        | .switch u =>
          let vs := p.2.filterMap fun | .host _ => none | .switch v => some v
          a.insert u (vs.mergeSort (· ≥ ·))
        | .host _ => a) acc
      (∀ u, u ∈ out ↔ u ∈ acc ∨ ∃ ns, (.switch u, ns) ∈ xs) ∧
      (∀ u v, v ∈ out.getD u [] ↔ v ∈ acc.getD u [] ∨
        ∃ ns, (.switch u, ns) ∈ xs ∧ .switch v ∈ ns) := by
    intro xs
    induction xs with
    | nil => intro acc _ _; simp
    | cons p xs ih =>
      intro acc hNd hDisj
      obtain ⟨hNotIn, hNd'⟩ := List.nodup_cons.mp hNd
      rcases p with ⟨ep, ns⟩
      cases ep with
      | host h =>
        simp only [List.foldl_cons]
        obtain ⟨hM, hG⟩ := ih acc hNd' (fun ep' ns' h' => hDisj ep' ns' (List.mem_cons_of_mem _ h'))
        refine ⟨fun u => ?_, fun u v => ?_⟩
        · rw [hM u]; simp
        · rw [hG u v]; simp
      | switch sw =>
        simp only [List.foldl_cons]
        set vs := (ns.filterMap fun | .host _ => none | .switch v => some v).mergeSort (· ≥ ·)
        have hDisj' : ∀ ep' ns', (ep', ns') ∈ xs → ∀ a, a ∉ acc.insert sw vs ∨ ep' ≠ .switch a := by
          intro ep' ns' h' a
          rw [Std.HashMap.mem_insert, beq_iff_eq, not_or]
          by_cases hEq : sw = a
          · subst hEq
            exact Or.inr fun hEp => hNotIn (List.mem_map.mpr ⟨(ep', ns'), h', hEp⟩)
          · rcases hDisj ep' ns' (List.mem_cons_of_mem _ h') a with hA | hEp
            · exact Or.inl ⟨hEq, hA⟩
            · exact Or.inr hEp
        obtain ⟨hM, hG⟩ := ih (acc.insert sw vs) hNd' hDisj'
        have hSwNotAcc : sw ∉ acc := by
          rcases hDisj (.switch sw) ns List.mem_cons_self sw with hA | hNe
          · exact hA
          · exact absurd rfl hNe
        have hAccNone : acc.getD sw [] = [] := by
          rw [hm_getD_eq]
          cases hQ : acc.get? sw with
          | none => rfl
          | some _ => exact absurd ((hm_mem_iff_isSome_get? acc sw).mpr (by rw [hQ]; rfl)) hSwNotAcc
        refine ⟨fun u => ?_, fun u v => ?_⟩
        · rw [hM u, Std.HashMap.mem_insert, beq_iff_eq]
          simp only [List.mem_cons, Prod.mk.injEq, Endpoint.switch.injEq]
          constructor
          · rintro ((rfl | hA) | ⟨ns', hIn⟩)
            · exact Or.inr ⟨ns, Or.inl ⟨rfl, rfl⟩⟩
            · exact Or.inl hA
            · exact Or.inr ⟨ns', Or.inr hIn⟩
          · rintro (hA | ⟨ns', ⟨rfl, rfl⟩ | hIn⟩)
            · exact Or.inl (Or.inr hA)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨ns', hIn⟩
        · rw [hG u v, Std.HashMap.getD_insert]
          by_cases hEq : sw == u
          · have hEq' : sw = u := beq_iff_eq.mp hEq
            subst hEq'
            simp only [beq_self_eq_true, ↓reduceIte, hAccNone, List.not_mem_nil, false_or, vs,
              List.mem_mergeSort, List.mem_filterMap, List.mem_cons, Prod.mk.injEq]
            constructor
            · rintro (⟨e, he, hSome⟩ | ⟨ns', hIn, hvIn⟩)
              · cases e with
                | host _ => simp at hSome
                | switch w =>
                  simp only [Option.some.injEq] at hSome; subst hSome
                  exact ⟨ns, Or.inl ⟨trivial, rfl⟩, he⟩
              · exact ⟨ns', Or.inr hIn, hvIn⟩
            · rintro ⟨ns', ⟨_, rfl⟩ | hIn, hvIn⟩
              · exact Or.inl ⟨.switch v, hvIn, rfl⟩
              · exact Or.inr ⟨ns', hIn, hvIn⟩
          · have hNe : sw ≠ u := fun h => hEq (beq_iff_eq.mpr h)
            simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
              Endpoint.switch.injEq]
            constructor
            · rintro (hA | ⟨ns', hIn, hvIn⟩)
              · exact Or.inl hA
              · exact Or.inr ⟨ns', Or.inr hIn, hvIn⟩
            · rintro (hA | ⟨ns', ⟨hEqSw, _⟩ | hIn, hvIn⟩)
              · exact Or.inl hA
              · exact absurd hEqSw.symm hNe
              · exact Or.inr ⟨ns', hIn, hvIn⟩
  have hAdjEq : switchAdjOf fabric.fwdAdj =
      fabric.fwdAdj.toList.foldl (fun (a : Std.HashMap Nat (List Nat)) p =>
        match p.1 with
        | .switch u =>
          let vs := p.2.filterMap fun | .host _ => none | .switch v => some v
          a.insert u (vs.mergeSort (· ≥ ·))
        | .host _ => a) ∅ := by
    unfold switchAdjOf
    dsimp only [Id.run, pure]
    rw [Std.HashMap.forIn_eq_forIn_toList]
    have hBody : ∀ (xs : List (Endpoint × List Endpoint)) (acc : Std.HashMap Nat (List Nat)),
        (forIn xs acc (fun p adj =>
          match p.1 with
          | .switch u =>
            let vs := p.2.filterMap fun | .host _ => none | .switch v => some v
            pure (.yield (adj.insert u (vs.mergeSort (· ≥ ·))))
          | _ => pure (.yield adj)) : Id (Std.HashMap Nat (List Nat))) =
        xs.foldl (fun a p =>
          match p.1 with
          | .switch u =>
            let vs := p.2.filterMap fun | .host _ => none | .switch v => some v
            a.insert u (vs.mergeSort (· ≥ ·))
          | .host _ => a) acc := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons p xs ih =>
        intro acc
        rw [List.forIn_cons, List.foldl_cons]
        cases p.1 with
        | host _ => exact ih acc
        | switch u => exact ih _
    exact hBody fabric.fwdAdj.toList ∅
  have hNdKeys : (fabric.fwdAdj.toList.map Prod.fst).Nodup := hm_toList_fst_nodup fabric.fwdAdj
  obtain ⟨hMem, hGet⟩ := hFold fabric.fwdAdj.toList ∅ hNdKeys (by simp)
  rw [← hAdjEq] at hMem hGet
  have hSwitchEdge : ∀ u v, v ∈ (switchAdjOf fabric.fwdAdj).getD u [] ↔
      (graphOf m count).Edge u v := by
    intro u v
    rw [hGet u v]
    simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or]
    constructor
    · rintro ⟨ns, hPair, hvNs⟩
      have hG : fabric.fwdAdj.get? (.switch u) = some ns := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hPair
      have hIn : Endpoint.switch v ∈ fabric.fwdAdj.getD (.switch u) [] := by
        rw [hm_getD_eq, hG]; exact hvNs
      have hEdge := (hModel.fwdAdj_iff (.switch u) (.switch v)).mp hIn
      rcases hEdge with ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨a, b, h1, h2, hGEdge⟩
      · cases h1
      · cases h2
      · cases h1; cases h2; exact hGEdge
    · intro hGEdge
      have hIn : Endpoint.switch v ∈ fabric.fwdAdj.getD (.switch u) [] :=
        (hModel.fwdAdj_iff (.switch u) (.switch v)).mpr (Or.inr ⟨u, v, rfl, rfl, hGEdge⟩)
      rw [hm_getD_eq] at hIn
      cases hG : fabric.fwdAdj.get? (.switch u) with
      | none => rw [hG] at hIn; simp at hIn
      | some ns =>
        rw [hG] at hIn
        rw [Std.HashMap.get?_eq_getElem?] at hG
        exact ⟨ns, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hG, hIn⟩
  have hEdgeLt : ∀ u v, (graphOf m count).Edge u v → u < count ∧ v < count := by
    intro u v hE
    rcases hE with hIn | hIn
    · obtain ⟨l, hl, hM⟩ := List.mem_filterMap.mp hIn
      have hU := hUntagged l hl
      cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM hU
      obtain ⟨rfl, rfl⟩ := hM
      exact hU
    · obtain ⟨l, hl, hM⟩ := List.mem_filterMap.mp hIn
      have hU := hUntagged l hl
      cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM hU
      obtain ⟨rfl, rfl⟩ := hM
      exact ⟨hU.2, hU.1⟩
  refine ⟨fun u _ v => ?_, fun u v hv => ?_⟩
  · rw [hSwitchEdge u v]
    exact ⟨fun hE => ⟨hE, (hEdgeLt u v hE).2⟩, And.left⟩
  · have hE := (hSwitchEdge u v).mp hv
    have hE' : (graphOf m count).Edge v u := by
      rcases hE with h | h; exact Or.inr h; exact Or.inl h
    have hIn : Endpoint.switch u ∈ fabric.fwdAdj.getD (.switch v) [] :=
      (hModel.fwdAdj_iff (.switch v) (.switch u)).mpr (Or.inr ⟨v, u, rfl, rfl, hE'⟩)
    rw [hm_getD_eq] at hIn
    cases hG : fabric.fwdAdj.get? (.switch v) with
    | none => rw [hG] at hIn; simp at hIn
    | some ns =>
      rw [Std.HashMap.get?_eq_getElem?] at hG
      exact (hMem v).mpr (Or.inr ⟨ns, Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hG⟩)

/-- End-to-end ShortestPath routing bridge: for an untagged verified `shortest_path` manifest,
every route selected by `shortestPaths (switchAdjOf fabric.fwdAdj)` is a `ShortestSpec.Shortest`
walk in both directions, and `none` occurs iff the attachment switches are `ShortestSpec.Disconnected`. -/
theorem shortestPath_bridge (m : Manifest) (count : Nat) (fabric : VerifiedFabric)
    (hPol : m.policy = .shortestPath) (hTopo : m.topology = .graph count)
    (hUntagged : UntaggedSwitchLinks m count)
    (hOk : verifyFabric m = .ok fabric)
    (srcHost dstHost srcSw dstSw : Nat)
    (hSrc : fabric.hostAttach.get? srcHost = some srcSw)
    (hDst : fabric.hostAttach.get? dstHost = some dstSw) :
    let g := graphOf m count
    let paths := shortestPaths (switchAdjOf fabric.fwdAdj) srcSw
    srcSw < g.size ∧ dstSw < g.size ∧
    Answer g srcSw dstSw ((paths.get? dstSw).map List.reverse) ∧
    (∀ rev, paths.get? dstSw = some rev →
      Shortest g srcSw dstSw rev.reverse ∧ Shortest g dstSw srcSw rev ∧
      (∃ fwdHops, materializeHops fabric srcHost dstHost rev.reverse = .ok fwdHops) ∧
      (∃ revHops, materializeHops fabric dstHost srcHost rev = .ok revHops)) ∧
    (paths.get? dstSw = none ↔ Disconnected g srcSw dstSw) := by
  obtain ⟨hHostSw, hModel⟩ := verifyFabric_shortestPath_sound m count fabric hPol hTopo hOk
  obtain ⟨hS, hSMem, rfl, rfl⟩ := (hModel.hostAttach_iff srcHost srcSw).mp hSrc
  obtain ⟨hD, hDMem, rfl, rfl⟩ := (hModel.hostAttach_iff dstHost dstSw).mp hDst
  have hSrcLt : hS.switchId < (graphOf m count).size := hHostSw hS hSMem
  have hDstLt : hD.switchId < (graphOf m count).size := hHostSw hD hDMem
  obtain ⟨hAdj, hSymm⟩ := switchAdjOf_spec m count fabric hUntagged hModel
  obtain ⟨hSound, hComp, hAns⟩ :=
    shortestPaths_spec (graphOf m count) (switchAdjOf fabric.fwdAdj) hS.switchId hSrcLt hAdj hSymm
  -- Helper: any walk between `hS.switchId` and `hD.switchId` has every hop in `fabric.linkByEndpoints`.
  have hMat : ∀ (aHost bHost : HostDecl) (walk : List Nat),
      aHost ∈ m.hosts → bHost ∈ m.hosts → Walk (graphOf m count) aHost.switchId bHost.switchId walk →
      ∃ hops, materializeHops fabric aHost.hostId bHost.hostId walk = .ok hops := by
    intro aHost bHost walk haMem hbMem hW
    have hWalkHops : ∀ {x y : Nat} {q : List Nat}, Walk (graphOf m count) x y q →
        (∀ e ∈ RailSpec.hops q, ∃ a b, e = (.switch a, .switch b) ∧ (graphOf m count).Edge a b) ∧
        q.head? = some x ∧ q.getLast? = some y ∧ q ≠ [] := by
      intro x y q hq
      induction hq with
      | single _ => exact ⟨by simp [RailSpec.hops], rfl, rfl, List.cons_ne_nil _ _⟩
      | step _ hab hR ih =>
        obtain ⟨hH, hHead, hLast, _⟩ := ih
        cases hR with
        | single _ =>
          refine ⟨fun e he => ?_, rfl, rfl, List.cons_ne_nil _ _⟩
          simp only [RailSpec.hops, List.mem_singleton] at he
          subst he
          exact ⟨_, _, rfl, hab⟩
        | step _ _ _ =>
          refine ⟨fun e he => ?_, rfl, by simpa using hLast, List.cons_ne_nil _ _⟩
          simp only [RailSpec.hops, List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨_, _, rfl, hab⟩
          · exact hH e he'
    obtain ⟨hH, hHead, hLast, hNe⟩ := hWalkHops hW
    have hAllEdges : ∀ uv ∈ hopPairsOf aHost.hostId bHost.hostId walk,
        ∃ l, fabric.linkByEndpoints.get? uv = some l := by
      intro uv huv
      have hInMem : uv ∈ fabric.linkByEndpoints := by
        rw [hModel.linkByEndpoints_mem]
        rw [hopPairsOf_eq_links _ _ _ hNe] at huv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp huv
        simp only [RailSpec.links, hHead, hLast, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hp
        rcases hp with (rfl | hHop) | rfl
        · exact Or.inl ⟨aHost, haMem, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨a, b, rfl, hE⟩ := hH p hHop
          exact Or.inr ⟨a, b, rfl, rfl, hE⟩
        · exact Or.inl ⟨bHost, hbMem, Or.inr ⟨rfl, rfl⟩⟩
      exact Option.isSome_iff_exists.mp ((hm_mem_iff_isSome_get? fabric.linkByEndpoints uv).mp hInMem)
    -- Turn `∀ uv ∈ ps, ∃ l, ...` into `∃ ls, ps.mapM ... = some ls`.
    have hLift : ∀ (ps : List (Endpoint × Endpoint)),
        (∀ uv ∈ ps, ∃ l, fabric.linkByEndpoints.get? uv = some l) →
        ∃ ls, ps.mapM fabric.linkByEndpoints.get? = some ls := by
      intro ps
      induction ps with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons uv rest ih =>
        intro hAll
        obtain ⟨l, hl⟩ := hAll uv List.mem_cons_self
        obtain ⟨ls, hls⟩ := ih (fun x hx => hAll x (List.mem_cons_of_mem uv hx))
        exact ⟨l :: ls, by rw [List.mapM_cons, hl, hls]; rfl⟩
    obtain ⟨ls, hls⟩ := hLift _ hAllEdges
    have hDstLp : fabric.hostLp.get? bHost.hostId = some bHost.hostLp :=
      (hModel.hostLp_iff bHost.hostId bHost.hostLp).mpr ⟨bHost, hbMem, rfl, rfl⟩
    exact ⟨(expectedHopsOf ls bHost.hostLp).toArray,
      (materializeHops_iff fabric aHost.hostId bHost.hostId walk _).mpr ⟨ls, bHost.hostLp, hls, hDstLp, by simp⟩⟩
  refine ⟨hSrcLt, hDstLt, hAns hD.switchId hDstLt, fun rev hRev => ?_, hComp hD.switchId hDstLt⟩
  obtain ⟨hFwd, hBwd⟩ := hSound hD.switchId rev hRev
  exact ⟨hFwd, hBwd, hMat hS hD rev.reverse hSMem hDMem hFwd.1, hMat hD hS rev hDMem hSMem hBwd.1⟩

/-- Completeness of `verifyFabric` for well-formed untagged `shortest_path` manifests. -/
theorem verifyFabric_shortestPath_complete (m : Manifest) (count : Nat)
    (hPol : m.policy = .shortestPath) (hTopo : m.topology = .graph count)
    (hCount : count ≤ 2 ^ 32)
    (hNdHostId : (m.hosts.map (·.hostId)).Nodup)
    (hNdHostLp : (m.hosts.map (·.hostLp)).Nodup)
    (hHostSw : ∀ h ∈ m.hosts, h.switchId < count)
    (hUntagged : UntaggedSwitchLinks m count)
    (hIdNd : (m.links.map (·.linkId)).Nodup)
    (hEpNd : (m.links.map fun l => (l.src, l.dst)).Nodup)
    (hSwLpNd : ((m.links.filter fun l => match l.src with | .switch _ => true | .host _ => false).map (·.sendingLp)).Nodup)
    (hSwLpDisj : ∀ l ∈ m.links, ∀ sw, l.src = .switch sw → ∀ h ∈ m.hosts, l.sendingLp ≠ h.hostLp)
    (hHostLink : ∀ l ∈ m.links, ∀ hid, l.src = .host hid → ∃ h ∈ m.hosts, h.hostId = hid ∧ h.hostLp = l.sendingLp)
    (hLinksSub : ∀ l ∈ m.links, shortestEdge m count l.src l.dst)
    (hLinksCov : ∀ u v, shortestEdge m count u v → ∃ l ∈ m.links, l.src = u ∧ l.dst = v) :
    ∃ fabric, verifyFabric m = .ok fabric ∧ FabricModel m (shortestEdge m count) fabric := by
  have hHostInit : ∀ h ∈ m.hosts,
      (!({} : Std.HashMap Nat Nat).contains h.hostId) = true ∧
      (!({} : Std.HashMap Nat Endpoint).contains h.hostLp) = true := by simp
  obtain ⟨⟨ha, hl, lo, ee0⟩, hHostLoop⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).2 hNdHostId hNdHostLp hHostInit
  obtain ⟨_, _, _, hHa, hHl, hLo, hEe0⟩ :=
    (verifyHostLoop_spec m.hosts ({}, {}, {}, {}) (by simp)).1 (ha, hl, lo, ee0) hHostLoop
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_empty, reduceCtorEq, false_or,
    Std.HashSet.not_mem_empty] at hHa hHl hLo hEe0
  have hHostCheck : (forIn m.hosts PUnit.unit (fun h _ => do
      LeanGuard.Shared.require h.line (h.switchId < count) s!"unknown attachment switch {h.switchId}"
      pure (.yield PUnit.unit)) : Except String PUnit) = .ok PUnit.unit :=
    (verifyShortestHosts_spec m.hosts count).mpr hHostSw
  have hModBound : ∀ l ∈ m.links, match l.src, l.dst with
      | .switch u, .switch v => u % 2 ^ 32 < count ∧ v % 2 ^ 32 < count
      | _, _ => True := by
    intro l hlM
    have hU := hUntagged l hlM
    cases hS : l.src <;> cases hD : l.dst <;> simp only [hS, hD] at hU ⊢
    exact ⟨by rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hU.1 hCount)]; exact hU.1,
           by rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hU.2 hCount)]; exact hU.2⟩
  obtain ⟨ee, hLinkExp⟩ := (verifyShortestLinks_spec m.links count ee0).2 hModBound
  obtain ⟨_, hEeMem⟩ := (verifyShortestLinks_spec m.links count ee0).1 ee hLinkExp
  have hEdgeEquiv : ∀ uv, uv ∈ ee ↔ shortestEdge m count uv.1 uv.2 := by
    intro ⟨u, v⟩
    rw [hEeMem (u, v), hEe0 (u, v)]
    simp only [shortestEdge, graphOf, ShortestSpec.Graph.Edge, List.mem_filterMap, Prod.mk.injEq]
    constructor
    · rintro (⟨h, hh, hEq | hEq⟩ | ⟨l, hlM, a, b, hs, hd, hEq | hEq⟩)
      · exact Or.inl ⟨h, hh, Or.inl hEq⟩
      · exact Or.inl ⟨h, hh, Or.inr hEq⟩
      · rcases hEq with ⟨rfl, rfl⟩
        exact Or.inr ⟨a, b, rfl, rfl, Or.inl ⟨l, hlM, by simp [hs, hd]⟩⟩
      · rcases hEq with ⟨rfl, rfl⟩
        exact Or.inr ⟨b, a, rfl, rfl, Or.inr ⟨l, hlM, by simp [hs, hd]⟩⟩
    · rintro (⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨a, b, rfl, rfl, ⟨l, hlM, hM⟩ | ⟨l, hlM, hM⟩⟩)
      · exact Or.inl ⟨h, hh, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨h, hh, Or.inr ⟨rfl, rfl⟩⟩
      · cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM
        obtain ⟨rfl, rfl⟩ := hM
        exact Or.inr ⟨l, hlM, _, _, hS, hD, Or.inl ⟨rfl, rfl⟩⟩
      · cases hS : l.src <;> cases hD : l.dst <;> simp [hS, hD] at hM
        obtain ⟨rfl, rfl⟩ := hM
        exact Or.inr ⟨l, hlM, _, _, hS, hD, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨out, hLinkLoop, hOutSz⟩ := verifyLinkLoop_complete hl ee m.links (lo, {}, {}, {}, {}, {})
    hIdNd hEpNd hSwLpNd (by simp) (by simp)
    (fun l hlM => (hEdgeEquiv (l.src, l.dst)).mpr (hLinksSub l hlM))
    (fun l hlM hid hSrc => by
      obtain ⟨h, hh, rfl, hLp⟩ := hHostLink l hlM hid hSrc
      exact (hHl h.hostId l.sendingLp).mpr ⟨h, hh, rfl, hLp⟩)
    (fun l hlM sw hSrc => by
      simp only [Bool.not_eq_true']
      cases hC : lo.contains l.sendingLp with
      | false => rfl
      | true =>
        obtain ⟨ep, hEp⟩ := Option.isSome_iff_exists.mp (by rw [← hm_contains_iff_isSome lo]; exact hC)
        obtain ⟨h, hh, hLp, _⟩ := (hLo l.sendingLp ep).mp hEp
        exact absurd hLp.symm (hSwLpDisj l hlM sw hSrc h hh))
  -- Show `out.2.2.1.size = ee.size` because both hold the exact same set of edges!
  have hSub1 : (m.links.map fun l => (l.src, l.dst)) ⊆ ee.toList := by
    intro uv huv
    obtain ⟨l, hlM, rfl⟩ := List.mem_map.mp huv
    exact Std.HashSet.mem_toList.mpr ((hEdgeEquiv _).mpr (hLinksSub l hlM))
  have hSub2 : ee.toList ⊆ (m.links.map fun l => (l.src, l.dst)) := by
    intro uv huv
    obtain ⟨l, hlM, hS, hD⟩ := hLinksCov uv.1 uv.2 ((hEdgeEquiv uv).mp (Std.HashSet.mem_toList.mp huv))
    exact List.mem_map.mpr ⟨l, hlM, by rcases uv with ⟨u, v⟩; simp [hS, hD]⟩
  have hEeNd : ee.toList.Nodup :=
    (Std.HashSet.distinct_toList (m := ee)).imp fun h hEq => by subst hEq; simp at h
  have hLe1 := nodup_length_le_of_subset hEpNd hSub1
  have hLe2 := nodup_length_le_of_subset hEeNd hSub2
  rw [List.length_map, Std.HashSet.length_toList] at hLe1 hLe2
  have hSzEq : out.2.2.1.size = ee.size := by
    rw [hOutSz, Std.HashMap.size_empty, Nat.zero_add]
    omega
  have hVer : verifyFabric m = .ok
      { hostAttach := ha, hostLp := hl, linkById := out.2.1, linkByEndpoints := out.2.2.1,
        lpOwner := out.1, switchLpEgress := out.2.2.2.1, fwdAdj := out.2.2.2.2.1,
        revAdj := out.2.2.2.2.2 } := by
    unfold verifyFabric
    rw [bind_ok_iff]
    refine ⟨(ha, hl, lo, ee0), hHostLoop, ?_⟩
    simp only [hPol, hTopo]
    rw [bind_ok_iff]
    refine ⟨PUnit.unit, hHostCheck, ?_⟩
    rw [bind_ok_iff]
    refine ⟨ee, hLinkExp, ?_⟩
    rw [bind_ok_iff]
    refine ⟨out, hLinkLoop, ?_⟩
    simp only [hSzEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, except_pure]
  exact ⟨_, hVer, finish_verifyFabric hNdHostId hNdHostLp hHa hHl hLo hEdgeEquiv hLinkLoop hSzEq⟩

/-- Reverse-BFS hop optimality theorem for `checkRows`: whenever `checkRows` checks
`dSrc = dDst + 1` on a link `(u, v)` against `computeReverseDistances fabric.revAdj terminal`,
the hop strictly decreases the exact minimum hop distance to `terminal`. -/
theorem checkRows_hop_optimal {m : Manifest} {Edge : Endpoint → Endpoint → Prop}
    {fabric : VerifiedFabric} (hModel : FabricModel m Edge fabric)
    (u v terminal : Endpoint) (dSrc dDst : Nat)
    (hSrc : (computeReverseDistances fabric.revAdj terminal).get? u = some dSrc)
    (hDst : (computeReverseDistances fabric.revAdj terminal).get? v = some dDst)
    (hDec : dSrc = dDst + 1) :
    MinDist Edge u terminal (dDst + 1) ∧ MinDist Edge v terminal dDst := by
  have h1 := (computeReverseDistances_exact hModel.revAdj_iff u dSrc).mp hSrc
  have h2 := (computeReverseDistances_exact hModel.revAdj_iff v dDst).mp hDst
  rw [hDec] at h1
  exact ⟨h1, h2⟩

end ShortestGuard
