import Proof.Collective.Admission
import Proof.Collective.DependencySpec

/-! The `after` rules of one dependent (`groups::dependent`): the shipped check accepts exactly
the lists that meet the documented rules, given a lookup that answers by name. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

/-- A listed group's hosts, as naturals. -/
def theirsOf : scenario.compile.groups.Found → List Nat
  | .Compute theirs => ulist theirs.val
  | .Collective theirs _ => ulist theirs.val

def isComputeFound : scenario.compile.groups.Found → Bool
  | .Compute _ => true
  | .Collective _ _ => false

/-- A listed collective's rank count must exceed one; a compute group has no such rule. -/
def staged : scenario.compile.groups.Found → Prop
  | .Compute _ => True
  | .Collective _ n => 1 < n.val

/-- The lookup's contract: it answers `find` by the model `F`, compares names by equality, and
`sorted` returns a list with the same hosts on which `contains` answers membership. -/
structure LookupOk {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) : Prop where
  find : ∀ nm, LI.find lookup nm = ok (F nm)
  same : ∀ a b, LI.same lookup a b = ok (decide (a = b))
  sorted : ∀ hosts : Slice U64, ∃ v : alloc.vec.Vec U64, LI.sorted lookup hosts = ok v ∧
    v.val.length = hosts.val.length ∧
    ∀ h, LI.contains lookup (alloc.vec.Vec.deref v) h = ok (decide (h.val ∈ ulist hosts.val))

/-- The documented rules for one dependent's `after` list `names`: each name listed once and
known, a listed collective with at least two ranks, each listed group whose hosts are not the
dependent's own list meets a start, every start runs a listed group unless one runs on the
dependent's own list. A rendezvous may gate a subset of its hosts. A collective with a list follows a compute group. -/
structure GroupRules (rendezvous : Bool) (F : String → Option scenario.compile.groups.Found) (names : List String)
    (hosts starts : List Nat) (collective : Bool) : Prop where
  once : names.Nodup
  known : ∀ nm ∈ names, ∃ f, F nm = some f ∧ staged f
  meets : ∀ nm ∈ names, ∀ f, F nm = some f → theirsOf f ≠ hosts →
    ∃ h ∈ starts, h ∈ theirsOf f
  covers : rendezvous = false → names ≠ [] → (∀ nm ∈ names, ∀ f, F nm = some f → theirsOf f ≠ hosts) →
    ∀ h ∈ starts, ∃ nm ∈ names, ∃ f, F nm = some f ∧ h ∈ theirsOf f
  gated : collective = true → names ≠ [] →
    ∃ nm ∈ names, ∃ f, F nm = some f ∧ isComputeFound f = true

abbrev Rules := GroupRules false

/-! ## The small loops -/

theorem same_hosts_loop_spec (a b : Slice U64) (hlen : a.val.length = b.val.length) :
    ∀ (index : Usize), index.val ≤ a.val.length →
      scenario.compile.groups.same_hosts_loop a b index =
        ok (decide (a.val.drop index.val = b.val.drop index.val)) := by
  intro index hle
  rw [scenario.compile.groups.same_hosts_loop.eq_def]
  by_cases hl : index < Slice.len a
  · simp only [hl, ite_true]
    have hl' : index.val < a.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec a index hl')
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec b index (by simp [Slice.length]; omega))
    simp only [hx, hy, bind_ok]
    have dropa : a.val.drop index.val = x :: a.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']; simp [xv]
    have dropb : b.val.drop index.val = y :: b.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]; simp [yv]
    split
    · next ne =>
      have : x ≠ y := by simpa using ne
      simp [dropa, dropb, this]
    · next eq =>
      have : x = y := UScalar.eq_of_val_eq (by simpa using eq)
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := a.property; scalar_tac))
      simp only [hi2, bind_ok]
      rw [same_hosts_loop_spec a b hlen i2 (by simp at i2v; omega)]
      simp [dropa, dropb, this, i2v]
  · have : ¬ index.val < a.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    have e1 : a.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have e2 : b.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [e1, e2]
termination_by index => a.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem same_hosts_spec (a b : Slice U64) :
    scenario.compile.groups.same_hosts a b = ok (decide (ulist a.val = ulist b.val)) := by
  unfold scenario.compile.groups.same_hosts
  have inj : ulist a.val = ulist b.val ↔ a.val = b.val := by
    constructor
    · intro h; apply List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e); exact h
    · intro h; rw [h]
  by_cases hl : a.val.length = b.val.length
  · have : ¬ (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      exact UScalar.eq_of_val_eq (by simpa [Slice.len] using hl)
    simp only [this]
    rw [same_hosts_loop_spec a b hl 0#usize (by simp)]
    simp [inj]
  · have : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply hl; simpa [Slice.len] using congrArg UScalar.val e
    simp only [this, ite_true]
    have : ¬ a.val = b.val := fun e => hl (by rw [e])
    simp [inj, this]

theorem repeated_loop_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (names : Slice String) (index : Usize) (hi : index.val < names.val.length) :
    ∀ (earlier : Usize), earlier.val ≤ index.val →
      scenario.compile.groups.repeated_loop LI lookup names index earlier =
        ok (decide (names.val[index.val] ∈ (names.val.take index.val).drop earlier.val)) := by
  intro earlier hle
  rw [scenario.compile.groups.repeated_loop.eq_def]
  by_cases hl : earlier < index
  · simp only [hl, ite_true]
    have hl' : earlier.val < index.val := by scalar_tac
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec names earlier (by
      simp [Slice.length]; omega))
    obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec names index (by simpa [Slice.length]))
    simp only [hx, hy, bind_ok, hL.same]
    have drop : (names.val.take index.val).drop earlier.val =
        x :: (names.val.take index.val).drop (earlier.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [xv]
    rw [drop]
    by_cases e : x = y
    · simp [e, yv]
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := earlier) (y := 1#usize) (by
        have := names.property; scalar_tac))
      simp only [hi2, bind_ok]
      rw [repeated_loop_spec LI lookup F hL names index hi i2 (by simp at i2v; omega)]
      have : names.val[index.val] ≠ x := by rw [← yv]; exact Ne.symm e
      simp [i2v, this]
  · have : earlier.val = index.val := by scalar_tac
    simp only [hl, ite_false]
    simp [this]
termination_by earlier => index.val - earlier.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem repeated_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (names : Slice String) (index : Usize) (hi : index.val < names.val.length) :
    scenario.compile.groups.repeated LI lookup names index =
      ok (decide (names.val[index.val] ∈ names.val.take index.val)) := by
  unfold scenario.compile.groups.repeated
  rw [repeated_loop_spec LI lookup F hL names index hi 0#usize (by simp)]
  simp

/-- `meets` answers whether some start lies in the listed group's hosts. -/
theorem meets_loop_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (sorted : Slice U64) (theirs : List Nat)
    (hc : ∀ h, LI.contains lookup sorted h = ok (decide (h.val ∈ theirs))) (starts : Slice U64) :
    ∀ (index : Usize), index.val ≤ starts.val.length →
      scenario.compile.groups.meets_loop LI lookup sorted starts index =
        ok (decide (∃ h ∈ ulist (starts.val.drop index.val), h ∈ theirs)) := by
  intro index hle
  rw [scenario.compile.groups.meets_loop.eq_def]
  by_cases hl : index < Slice.len starts
  · simp only [hl, ite_true]
    have hl' : index.val < starts.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec starts index hl')
    simp only [hx, bind_ok, hc]
    have drop : starts.val.drop index.val = x :: starts.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']; simp [xv]
    rw [drop]
    by_cases e : x.val ∈ theirs
    · simp [e, ulist]
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := starts.property; scalar_tac))
      simp only [hi2, bind_ok]
      rw [meets_loop_spec LI lookup sorted theirs hc starts i2 (by simp at i2v; omega)]
      simp [i2v, ulist, e]
  · have : ¬ index.val < starts.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    have e1 : starts.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [e1, ulist]
termination_by index => starts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

/-- `covered` answers whether some list of `others` holds `host`. -/
theorem covered_loop_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (others : Slice (alloc.vec.Vec U64)) (sets : List (List Nat))
    (hlen : others.val.length = sets.length)
    (hc : ∀ i (hi : i < others.val.length), ∀ h,
      LI.contains lookup (alloc.vec.Vec.deref (others.val[i])) h =
        ok (decide (h.val ∈ sets[i]'(by omega)))) (host : U64) :
    ∀ (index : Usize), index.val ≤ others.val.length →
      scenario.compile.groups.covered_loop LI lookup others host index =
        ok (decide (∃ s ∈ sets.drop index.val, host.val ∈ s)) := by
  intro index hle
  rw [scenario.compile.groups.covered_loop.eq_def]
  by_cases hl : index < Slice.len others
  · simp only [hl, ite_true]
    have hl' : index.val < others.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec others index hl')
    simp only [hx, bind_ok]
    rw [xv, hc index.val hl' host]
    have drop : sets.drop index.val = sets[index.val] :: sets.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    have iff : (∃ s ∈ sets.drop index.val, host.val ∈ s) ↔
        (host.val ∈ sets[index.val] ∨ ∃ s ∈ sets.drop (index.val + 1), host.val ∈ s) := by
      rw [drop]
      constructor
      · rintro ⟨s, hs, hm⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl hm
        · exact Or.inr ⟨s, hs, hm⟩
      · rintro (hm | ⟨s, hs, hm⟩)
        · exact ⟨_, List.mem_cons_self, hm⟩
        · exact ⟨s, List.mem_cons_of_mem _ hs, hm⟩
    by_cases e : host.val ∈ sets[index.val]
    · have : (∃ s ∈ sets.drop index.val, host.val ∈ s) := iff.mpr (Or.inl e)
      simp [e, this]
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := others.property; scalar_tac))
      simp only [hi2, bind_ok]
      rw [covered_loop_spec LI lookup others sets hlen hc host i2 (by simp at i2v; omega)]
      have : (∃ s ∈ sets.drop index.val, host.val ∈ s) ↔ ∃ s ∈ sets.drop (index.val + 1),
          host.val ∈ s := by rw [iff]; simp [e]
      simp only [i2v, this]; simp
  · have : ¬ index.val < others.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    have e1 : sets.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [e1]
termination_by index => others.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem covered_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (others : Slice (alloc.vec.Vec U64)) (sets : List (List Nat))
    (hlen : others.val.length = sets.length)
    (hc : ∀ i (hi : i < others.val.length), ∀ h,
      LI.contains lookup (alloc.vec.Vec.deref (others.val[i])) h =
        ok (decide (h.val ∈ sets[i]'(by omega)))) (host : U64) :
    scenario.compile.groups.covered LI lookup others host =
      ok (decide (∃ s ∈ sets, host.val ∈ s)) := by
  unfold scenario.compile.groups.covered
  rw [covered_loop_spec LI lookup others sets hlen hc host 0#usize (by simp)]
  simp

/-- `uncovered` returns the first start that no list holds. -/
theorem uncovered_loop_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (others : Slice (alloc.vec.Vec U64)) (sets : List (List Nat))
    (hlen : others.val.length = sets.length)
    (hc : ∀ i (hi : i < others.val.length), ∀ h,
      LI.contains lookup (alloc.vec.Vec.deref (others.val[i])) h =
        ok (decide (h.val ∈ sets[i]'(by omega)))) (starts : Slice U64) :
    ∀ (index : Usize), index.val ≤ starts.val.length →
      ∃ r, scenario.compile.groups.uncovered_loop LI lookup others starts index = ok r ∧
        (r = none ↔ ∀ h ∈ ulist (starts.val.drop index.val), ∃ s ∈ sets, h ∈ s) := by
  intro index hle
  rw [scenario.compile.groups.uncovered_loop.eq_def]
  by_cases hl : index < Slice.len starts
  · simp only [hl, ite_true]
    have hl' : index.val < starts.val.length := by simpa [Slice.len] using hl
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec starts index hl')
    simp only [hx, bind_ok]
    rw [covered_spec LI lookup others sets hlen hc x]
    have drop : starts.val.drop index.val = x :: starts.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']; simp [xv]
    rw [drop]
    by_cases e : ∃ s ∈ sets, x.val ∈ s
    · simp only [e, decide_true, ite_true]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := starts.property; scalar_tac))
      simp only [hi2, bind_ok]
      obtain ⟨r, hr, rv⟩ := uncovered_loop_spec LI lookup others sets hlen hc starts i2
        (by simp at i2v; omega)
      refine ⟨r, hr, ?_⟩
      rw [rv, i2v]
      simp only [ulist, List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨e, h⟩, fun h => h.2⟩
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨some index, by simp, ?_⟩
      simp only [reduceCtorEq, false_iff, ulist, List.map_cons, List.mem_cons, forall_eq_or_imp,
        not_and]
      intro h; exact absurd h e
  · have : ¬ index.val < starts.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    have e1 : starts.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [e1, ulist]
termination_by index => starts.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

/-- The host lists the check keeps for the coverage rule: one per listed group, in order, whose
hosts are not the dependent's own list. -/
def keptSets (F : String → Option scenario.compile.groups.Found) (hosts : List Nat)
    (names : List String) : List (List Nat) :=
  names.filterMap fun nm => match F nm with
    | some f => if theirsOf f = hosts then none else some (theirsOf f)
    | none => none

theorem keptSets_append (F : String → Option scenario.compile.groups.Found) (hosts : List Nat)
    (a b : List String) : keptSets F hosts (a ++ b) = keptSets F hosts a ++ keptSets F hosts b := by
  simp [keptSets, List.filterMap_append]

/-- What the loop has established for the names `pre` it has read. -/
structure DepInv {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (pre : List String) (hosts starts : List Nat)
    (fc : Bool) (others : alloc.vec.Vec (alloc.vec.Vec U64)) : Prop where
  once : pre.Nodup
  known : ∀ nm ∈ pre, ∃ f, F nm = some f ∧ staged f
  meets : ∀ nm ∈ pre, ∀ f, F nm = some f → theirsOf f ≠ hosts →
    ∃ h ∈ starts, h ∈ theirsOf f
  compute : fc = true ↔ ∃ nm ∈ pre, ∃ f, F nm = some f ∧ isComputeFound f = true
  kept : others.val.length = (keptSets F hosts pre).length
  answers : ∀ j (hj : j < others.val.length), ∀ h,
    LI.contains lookup (alloc.vec.Vec.deref (others.val[j])) h =
      ok (decide (h.val ∈ (keptSets F hosts pre)[j]'(by rw [← kept]; exact hj)))

theorem take_succ_eq {α} (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

/-- The final checks once every name is read. -/
theorem dependent_final {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (names : Slice String) (collective rendezvous : Bool) (hosts starts : Slice U64) (fc : Bool)
    (others : alloc.vec.Vec (alloc.vec.Vec U64))
    (inv : DepInv LI lookup F names.val (ulist hosts.val) (ulist starts.val) fc others) :
    ∃ r, scenario.compile.groups.dependent_loop LI lookup names collective rendezvous hosts starts fc
        others (UScalar.ofNatCore names.val.length (by have := names.property; scalar_tac)) =
      ok r ∧ (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val) collective) := by
  rw [scenario.compile.groups.dependent_loop.eq_def]
  have nl : ¬ (UScalar.ofNatCore names.val.length (by have := names.property; scalar_tac) :
      Usize) < Slice.len names := by
    simp [Slice.len]
  simp only [nl, ite_false]
  set S := keptSets F (ulist hosts.val) names.val with hS
  -- The coverage rule is vacuous unless every listed group runs on another list.
  have allOther : (∀ nm ∈ names.val, ∀ f, F nm = some f → theirsOf f ≠ ulist hosts.val) →
      S.length = names.val.length := by
    intro h
    rw [hS, keptSets, List.filterMap_length_eq_length]
    intro nm hm
    obtain ⟨f, hf, _⟩ := inv.known nm hm
    simp [hf, h nm hm f hf]
  have gate : collective = true → names.val ≠ [] → (fc = true ↔
      ∃ nm ∈ names.val, ∃ f, F nm = some f ∧ isComputeFound f = true) := fun _ _ => inv.compute
  -- The result of the compute gate.
  have gated : ∃ r, (if collective = true then
        (do let b1 ← core.slice.Slice.is_empty names
            if b1 = true then ok (core.result.Result.Ok ())
            else if fc = true then ok (core.result.Result.Ok ())
            else ok (core.result.Result.Err scenario.compile.groups.Unmet.Collective))
        else ok (core.result.Result.Ok () : core.result.Result Unit scenario.compile.groups.Unmet)) =
          ok r ∧ (r = .Ok () ↔ (collective = true → names.val ≠ [] →
            ∃ nm ∈ names.val, ∃ f, F nm = some f ∧ isComputeFound f = true)) := by
    by_cases hc : collective = true
    · simp only [hc, ite_true, core.slice.Slice.is_empty, bind_ok]
      by_cases he : names.val = []
      · have : names.length = 0 := by simp [Slice.length, he]
        simp [this, he]
      · have : ¬ names.length = 0 := by simp [Slice.length]; exact he
        simp only [this, decide_false, Bool.false_eq_true, ite_false]
        by_cases hf : fc = true
        · simp [hf, he]; exact inv.compute.mp hf
        · simp only [hf, ite_false, Bool.false_eq_true]
          refine ⟨.Err .Collective, by simp [hf], ?_⟩
          simp only [reduceCtorEq, false_iff]
          intro h; exact hf (inv.compute.mpr (h trivial he))
    · simp [hc]
  have rules : ∀ (cov : names.val ≠ [] → (∀ nm ∈ names.val, ∀ f, F nm = some f →
        theirsOf f ≠ ulist hosts.val) → ∀ h ∈ ulist starts.val, ∃ nm ∈ names.val, ∃ f,
          F nm = some f ∧ h ∈ theirsOf f),
      (collective = true → names.val ≠ [] →
        ∃ nm ∈ names.val, ∃ f, F nm = some f ∧ isComputeFound f = true) →
      GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val) collective :=
    fun cov g => ⟨inv.once, inv.known, inv.meets, fun _ => cov, g⟩
  cases rendezvous
  case true =>
    obtain ⟨r, hr, rv⟩ := gated
    refine ⟨r, hr, ?_⟩
    rw [rv]
    exact ⟨fun g => ⟨inv.once, inv.known, inv.meets, by simp, g⟩, fun h => h.gated⟩
  simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.is_empty, bind_ok]
  by_cases he : others.length = 0
  · simp only [he, decide_true, ite_true]
    obtain ⟨r, hr, rv⟩ := gated
    refine ⟨r, hr, ?_⟩
    rw [rv]
    constructor
    · intro g
      refine rules (fun hne hall => ?_) g
      have h1 := allOther hall
      have h2 : others.val.length = 0 := by simpa [alloc.vec.Vec.length] using he
      have h3 := inv.kept
      rw [← hS] at h3
      exact absurd (by omega : names.val.length = 0) (by simpa using hne)
    · exact fun h => h.gated
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    by_cases hlen : alloc.vec.Vec.len others = Slice.len names
    · simp only [hlen, ite_true]
      have lv : others.val.length = names.val.length := by
        simpa [alloc.vec.Vec.len, Slice.len] using congrArg UScalar.val hlen
      obtain ⟨u, hu, uv⟩ := uncovered_loop_spec LI lookup (alloc.vec.Vec.deref others) S
        (by simpa using inv.kept) (fun j hj h => by simpa using inv.answers j (by simpa using hj) h)
        starts 0#usize (by simp)
      simp only [scenario.compile.groups.uncovered, hu, bind_ok]
      -- Every listed group runs on another list, since all were kept.
      have kept_all : S.length = names.val.length := by rw [← inv.kept, lv]
      have other : ∀ nm ∈ names.val, ∀ f, F nm = some f → theirsOf f ≠ ulist hosts.val := by
        intro nm hm f hf heq
        have h2 := (List.filterMap_length_eq_length).mp (by rw [hS] at kept_all; exact kept_all) nm hm
        simp [hf, heq] at h2
      have members : ∀ h, (∃ s ∈ S, h ∈ s) ↔ ∃ nm ∈ names.val, ∃ f, F nm = some f ∧
          h ∈ theirsOf f := by
        intro h
        simp only [hS, keptSets, List.mem_filterMap]
        constructor
        · rintro ⟨s, ⟨nm, hm, hs⟩, hh⟩
          cases hf : F nm with
          | none => simp [hf] at hs
          | some f =>
            simp only [hf] at hs
            split at hs
            · simp at hs
            · simp only [Option.some.injEq] at hs; subst hs; exact ⟨nm, hm, f, hf, hh⟩
        · rintro ⟨nm, hm, f, hf, hh⟩
          refine ⟨theirsOf f, ⟨nm, hm, ?_⟩, hh⟩
          simp [hf, other nm hm f hf]
      cases u with
      | none =>
        obtain ⟨r, hr, rv⟩ := gated
        refine ⟨r, hr, ?_⟩
        rw [rv]
        have cov := uv.mp rfl
        constructor
        · intro g
          refine rules (fun _ _ h hh => (members h).mp (cov h (by simpa using hh))) g
        · exact fun h => h.gated
      | some start =>
        refine ⟨_, rfl, ?_⟩
        simp only [reduceCtorEq, false_iff]
        intro R
        apply (show (some start : Option Usize) ≠ none by simp)
        apply uv.mpr
        intro h hh
        have hne : names.val ≠ [] := by
          intro e; rw [e] at lv; simp at lv; exact he (by simpa [alloc.vec.Vec.length] using lv)
        exact (members h).mpr (R.covers rfl hne other h (by simpa using hh))
    · simp only [hlen, ite_false]
      obtain ⟨r, hr, rv⟩ := gated
      refine ⟨r, hr, ?_⟩
      rw [rv]
      constructor
      · intro g
        refine rules (fun _ hall => ?_) g
        exfalso
        apply hlen
        apply UScalar.eq_of_val_eq
        have h1 := allOther hall
        simp only [alloc.vec.Vec.len, Slice.len, UScalar.ofNatCore_val_eq]
        have h3 := inv.kept
        rw [← hS] at h3
        have : others.val.length = names.val.length := by rw [h3]; exact h1
        simpa using this
      · exact fun h => h.gated

/-- Reading one more listed name `nm` that names `f`. -/
theorem DepInv.extend {T : Type} {LI : scenario.compile.groups.Lookup T} {lookup : T}
    {F : String → Option scenario.compile.groups.Found} {pre : List String} {hosts starts : List Nat}
    {fc : Bool} {others : alloc.vec.Vec (alloc.vec.Vec U64)}
    (inv : DepInv LI lookup F pre hosts starts fc others) (nm : String) (hnot : nm ∉ pre)
    (f : scenario.compile.groups.Found) (hf : F nm = some f) (hs : staged f)
    (hm : theirsOf f ≠ hosts → ∃ h ∈ starts, h ∈ theirsOf f)
    (others' : alloc.vec.Vec (alloc.vec.Vec U64))
    (hothers : if theirsOf f = hosts then others' = others else
      ∃ v : alloc.vec.Vec U64, others'.val = others.val ++ [v] ∧
        ∀ h, LI.contains lookup (alloc.vec.Vec.deref v) h = ok (decide (h.val ∈ theirsOf f))) :
    DepInv LI lookup F (pre ++ [nm]) hosts starts (fc || isComputeFound f) others' := by
  have ks : keptSets F hosts (pre ++ [nm]) = keptSets F hosts pre ++
      (if theirsOf f = hosts then [] else [theirsOf f]) := by
    rw [keptSets_append]; congr 1
    by_cases e : theirsOf f = hosts <;> simp [keptSets, hf, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨inv.once, List.nodup_singleton _, by
      intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hnot ha⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inv.known x hx
    · simp at hx; subst hx; exact ⟨f, hf, hs⟩
  · intro x hx g hg hne
    rcases List.mem_append.mp hx with hx | hx
    · exact inv.meets x hx g hg hne
    · simp at hx; subst hx; rw [hf] at hg; cases hg; exact hm hne
  · rw [Bool.or_eq_true, inv.compute]
    constructor
    · rintro (⟨x, hx, g, hg, hc⟩ | hc)
      · exact ⟨x, List.mem_append_left _ hx, g, hg, hc⟩
      · exact ⟨nm, by simp, f, hf, hc⟩
    · rintro ⟨x, hx, g, hg, hc⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl ⟨x, hx, g, hg, hc⟩
      · simp at hx; subst hx; rw [hf] at hg; cases hg; exact Or.inr hc
  · rw [ks]
    by_cases e : theirsOf f = hosts
    · simp only [e, ite_true] at hothers; subst hothers; simp [e, inv.kept]
    · simp only [e, ite_false] at hothers
      obtain ⟨v, hv, _⟩ := hothers
      simp [e, hv, inv.kept]
  · intro j hj h
    by_cases e : theirsOf f = hosts
    · simp only [e, ite_true] at hothers; subst hothers
      have := inv.answers j hj h
      rw [this]; congr 2
      simp only [ks, e, ite_true, List.append_nil]
    · simp only [e, ite_false] at hothers
      obtain ⟨v, hv, hc⟩ := hothers
      have hj' : j < others.val.length + 1 := by rw [hv] at hj; simpa using hj
      by_cases ej : j < others.val.length
      · have g1 : others'.val[j] = others.val[j] := by simp [hv, List.getElem_append_left ej]
        rw [g1, inv.answers j ej h]
        congr 2
        simp [ks, e, List.getElem_append_left (by rw [← inv.kept]; exact ej)]
      · have ej' : j = others.val.length := by omega
        have g1 : others'.val[j] = v := by simp [hv, ej']
        rw [g1, hc h]
        congr 2
        simp [ks, e, ej', inv.kept]

/-- **The `after` rules of one dependent.** For a lookup that answers by `F`, the shipped check
accepts a dependent's list exactly when it meets the documented rules. -/
theorem dependent_loop_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (names : Slice String) (collective rendezvous : Bool) (hosts starts : Slice U64) :
    ∀ (index : Usize) (fc : Bool) (others : alloc.vec.Vec (alloc.vec.Vec U64)),
      index.val ≤ names.val.length →
      DepInv LI lookup F (names.val.take index.val) (ulist hosts.val) (ulist starts.val) fc
        others →
      ∃ r, scenario.compile.groups.dependent_loop LI lookup names collective rendezvous hosts starts fc
          others index = ok r ∧
        (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val) collective) := by
  intro index fc others hle inv
  by_cases hl : index.val < names.val.length
  · rw [scenario.compile.groups.dependent_loop.eq_def]
    have hl2 : index < Slice.len names := by simpa [Slice.len] using hl
    simp only [hl2, ite_true]
    rw [repeated_spec LI lookup F hL names index hl]
    simp only [bind_ok]
    have tk := take_succ_eq names.val index.val hl
    have notRules_once : ∀ i (hi : i < names.val.length), i = index.val →
        names.val[i] ∈ names.val.take i →
        ¬ GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val) collective := by
      intro i hi ei hin R
      subst ei
      have nd := R.once
      have : (names.val.take (index.val + 1)).Nodup := List.Nodup.sublist (List.take_sublist _ _) nd
      rw [tk] at this
      have := (List.nodup_append.mp this).2.2 _ hin _ (List.mem_singleton_self _)
      exact this rfl
    split
    · next hrep =>
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      exact notRules_once _ _ rfl (by simpa using hrep)
    · next hrep0 =>
      obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec names index (by simpa [Slice.length]))
      have hrep : x ∉ names.val.take index.val := by
        intro h; apply hrep0; simp only [decide_eq_true_eq]; convert h using 1; exact xv.symm
      simp only [hx, bind_ok, hL.find]
      have mem : names.val[index.val] ∈ names.val := List.getElem_mem _
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := names.property; scalar_tac))
      have take2 : names.val.take i2.val = names.val.take index.val ++ [x] := by
        have i2v' : i2.val = index.val + 1 := by simp at i2v; omega
        rw [i2v', tk, xv]
      cases hF : F x with
      | none =>
        simp only
        refine ⟨_, rfl, ?_⟩
        simp only [reduceCtorEq, false_iff]
        intro R
        obtain ⟨f, hf, _⟩ := R.known x (by rw [xv]; exact mem)
        rw [hF] at hf; cases hf
      | some f =>
        -- The common tail: compare host lists, then meet a start or refuse.
        have hosts_step : ∀ (th : Slice U64), ulist th.val = theirsOf f →
            ∀ (fc' : Bool), (fc' = (fc || isComputeFound f)) → staged f →
            ∃ r, (do
              let b1 ← scenario.compile.groups.same_hosts th hosts
              if b1 = true then do
                  let index1 ← index + 1#usize
                  scenario.compile.groups.dependent_loop LI lookup names collective rendezvous hosts starts
                    fc' others index1
                else do
                  let sorted ← LI.sorted lookup th
                  let b2 ← scenario.compile.groups.meets LI lookup (alloc.vec.Vec.deref sorted) starts
                  if b2 = true then do
                      let others1 ← alloc.vec.Vec.push others sorted
                      let index1 ← index + 1#usize
                      scenario.compile.groups.dependent_loop LI lookup names collective rendezvous hosts
                        starts fc' others1 index1
                    else ok (core.result.Result.Err (scenario.compile.groups.Unmet.Disjoint index)))
              = ok r ∧ (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val)
                collective) := by
          intro th thv fc' hfc hs
          rw [same_hosts_spec]
          simp only [bind_ok]
          by_cases eq : ulist th.val = ulist hosts.val
          · simp only [eq, decide_true, ite_true, hi2, bind_ok]
            have inv' := inv.extend x hrep f hF hs
              (fun hne => absurd (thv ▸ eq) hne) others (by simp [← thv, eq])
            rw [← take2, ← hfc] at inv'
            exact dependent_loop_spec LI lookup F hL names collective rendezvous hosts starts i2 fc' others
              (by simp at i2v; omega) inv'
          · simp only [eq, decide_false, Bool.false_eq_true, ite_false]
            obtain ⟨v, hv, vlen, vc⟩ := hL.sorted th
            simp only [hv, bind_ok, scenario.compile.groups.meets]
            rw [meets_loop_spec LI lookup (alloc.vec.Vec.deref v) (ulist th.val) vc starts 0#usize
              (by simp)]
            by_cases mt : ∃ h ∈ ulist (starts.val.drop (0#usize).val), h ∈ ulist th.val
            · simp only [mt, decide_true, ite_true]
              have room : others.val.length < Usize.max := by
                have k1 := inv.kept
                have : (keptSets F (ulist hosts.val) (names.val.take index.val)).length ≤
                    index.val := by
                  rw [keptSets]; exact (List.length_filterMap_le _ _).trans (by simp)
                have := names.property; scalar_tac
              obtain ⟨o1, ho1, o1v⟩ := success (alloc.vec.Vec.push_spec others v room)
              simp only [ho1, hi2, bind_ok]
              have inv' := inv.extend x hrep f hF hs
                (fun _ => by simpa [← thv] using mt) o1 (by
                  rw [← thv]; simp only [eq, ite_false]
                  exact ⟨v, o1v, fun h => by rw [vc h, thv]⟩)
              rw [← take2, ← hfc] at inv'
              exact dependent_loop_spec LI lookup F hL names collective rendezvous hosts starts i2 fc' o1
                (by simp at i2v; omega) inv'
            · simp only [mt, decide_false, Bool.false_eq_true, ite_false]
              refine ⟨.Err (.Disjoint index), by simp, ?_⟩
              simp only [reduceCtorEq, false_iff]
              intro R
              obtain ⟨h, hh, hm⟩ := R.meets x (by rw [xv]; exact mem) f hF (by rw [← thv]; exact eq)
              exact mt ⟨h, by simpa using hh, by rw [thv]; exact hm⟩
        cases f with
        | Compute theirs =>
          exact hosts_step theirs rfl true (by simp [isComputeFound]) trivial
        | Collective theirs n =>
          simp only
          by_cases hn : n ≤ 1#u64
          · simp only [hn, ite_true]
            refine ⟨_, rfl, ?_⟩
            simp only [reduceCtorEq, false_iff]
            intro R
            obtain ⟨g, hg, hs⟩ := R.known x (by rw [xv]; exact mem)
            rw [hF] at hg; cases hg
            simp only [staged] at hs; scalar_tac
          · simp only [hn, ite_false]
            exact hosts_step theirs rfl fc (by simp [isComputeFound]) (by simp only [staged]; scalar_tac)
  · have e : index.val = names.val.length := by omega
    have ie : index = UScalar.ofNatCore names.val.length (by have := names.property; scalar_tac) :=
      UScalar.eq_of_val_eq (by simp [e])
    rw [e, List.take_length] at inv
    rw [ie]
    exact dependent_final LI lookup F hL names collective rendezvous hosts starts fc others inv
termination_by index => names.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem dependent_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (names : Slice String) (collective rendezvous : Bool) (hosts starts : Slice U64) :
    ∃ r, scenario.compile.groups.dependent LI lookup (hosts, starts) names collective rendezvous = ok r ∧
      (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val) (ulist starts.val) collective) := by
  unfold scenario.compile.groups.dependent
  apply dependent_loop_spec LI lookup F hL names collective rendezvous hosts starts 0#usize false _ (by simp)
  refine ⟨by simp, by simp, by simp, by simp, by simp [keptSets, alloc.vec.Vec.new], ?_⟩
  intro j hj; simp [alloc.vec.Vec.new] at hj

end CollectiveProof
