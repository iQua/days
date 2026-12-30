import Proof.Collective.Resolution

/-! Group resolution as a whole (`plan::index`, `plan::check_all`, then `groups::acyclic` when a
named group lists another): it accepts a plan exactly when the plan's names are distinct, every
group's `after` list meets the rules, and the `after` edges form no cycle, which is the
specification's `Admissible`. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- The group table's answers: `count` groups, and each group's name (`none` for an unnamed
collective), hosts, algorithm (`none` for a compute group) and `after` list. -/
structure PlanAnswers {T : Type} (PI : scenario.compile.plan.Plan T) (plan : T) (count : Nat)
    (nm : Nat → Option String) (hs : Nat → Slice U64)
    (al : Nat → Option days_executor.image.CollectiveAlgorithm) (af : Nat → Slice String)
    (cts : Nat → Bool) : Prop where
  size : ∃ c : Usize, PI.count plan = ok c ∧ c.val = count
  named : ∀ g : Usize, g.val < count → PI.«name» plan g = ok (nm g.val)
  hosts : ∀ g : Usize, g.val < count → PI.hosts plan g = ok (hs g.val)
  algorithm : ∀ g : Usize, g.val < count → PI.algorithm plan g = ok (al g.val)
  after : ∀ g : Usize, g.val < count → PI.after plan g = ok (af g.val)
  rendezvous : ∀ g : Usize, g.val < count → PI.rendezvous plan g = ok (cts g.val)

/-- The names of the named groups among the first `k`. -/
def namedUpTo (nm : Nat → Option String) (k : Nat) : List String := (List.range k).filterMap nm

theorem namedUpTo_succ (nm : Nat → Option String) (k : Nat) :
    namedUpTo nm (k + 1) = namedUpTo nm k ++ (nm k).toList := by
  cases h : nm k <;> simp [namedUpTo, List.range_succ, List.filterMap_append, h]

theorem namedUpTo_sublist (nm : Nat → Option String) {a b : Nat} (h : a ≤ b) :
    (namedUpTo nm a).Sublist (namedUpTo nm b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold namedUpTo
  rw [List.range_add, List.filterMap_append]
  exact List.sublist_append_left _ _

/-- The name table's contract (`BTreeMap::insert`): adding a named group's name to the names
added so far (`R`) answers whether it was new, and records it when it was. -/
def NamesOk {T : Type} (NI : scenario.compile.plan.Names T) (nm : Nat → Option String)
    (R : T → List String → Prop) : Prop :=
  ∀ t seen (g : Usize) nam, R t seen → nm g.val = some nam →
    ∃ b t', NI.insert t g = ok (b, t') ∧ (b = true ↔ nam ∉ seen) ∧
      (b = true → R t' (seen ++ [nam]))

theorem index_loop_spec {T0 T1 : Type} (PI : scenario.compile.plan.Plan T0)
    (NI : scenario.compile.plan.Names T1) (plan : T0) {count : Nat} {nm : Nat → Option String}
    {hs : Nat → Slice U64} {al : Nat → Option days_executor.image.CollectiveAlgorithm}
    {af : Nat → Slice String} {cts : Nat → Bool} (hP : PlanAnswers PI plan count nm hs al af cts)
    {R : T1 → List String → Prop} (hN : NamesOk NI nm R) :
    ∀ (g : Usize) (t : T1), g.val ≤ count → R t (namedUpTo nm g.val) →
      (namedUpTo nm g.val).Nodup →
      ∃ r t', scenario.compile.plan.index_loop PI NI plan t g = ok (r, t') ∧
        (r = .Ok () ↔ (namedUpTo nm count).Nodup) := by
  intro g t hg hR hnd
  rw [scenario.compile.plan.index_loop.eq_def]
  obtain ⟨c, hc, cv⟩ := hP.size
  simp only [hc, bind_ok]
  by_cases hl : g < c
  · have hl' : g.val < count := by rw [← cv]; scalar_tac
    simp only [hl, ite_true, hP.named g hl', bind_ok]
    have hnext := namedUpTo_succ nm g.val
    obtain ⟨g1, hg1, g1v⟩ := success (Usize.add_spec (x := g) (y := 1#usize) (by
      have := c.hmax; scalar_tac))
    cases hn : nm g.val with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
        hg1, bind_ok]
      rw [hn] at hnext
      simp only [Option.toList_none, List.append_nil] at hnext
      apply index_loop_spec PI NI plan hP hN g1 t (by simp at g1v; omega)
      · rw [show g1.val = g.val + 1 by simpa using g1v, hnext]; exact hR
      · rw [show g1.val = g.val + 1 by simpa using g1v, hnext]; exact hnd
    | some nam =>
      simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
      obtain ⟨b, t', hb, bv, hR'⟩ := hN t _ g nam hR hn
      simp only [hb, bind_ok]
      rw [hn] at hnext
      simp only [Option.toList_some] at hnext
      cases b with
      | true =>
        simp only [ite_true, hg1, bind_ok]
        have hnot : nam ∉ namedUpTo nm g.val := bv.mp rfl
        apply index_loop_spec PI NI plan hP hN g1 t' (by simp at g1v; omega)
        · rw [show g1.val = g.val + 1 by simpa using g1v, hnext]; exact hR' rfl
        · rw [show g1.val = g.val + 1 by simpa using g1v, hnext]
          exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
            fun a ha b hb e => by simp at hb; subst hb; subst e; exact hnot ha⟩
      | false =>
        refine ⟨.Err g, t', by simp, ?_⟩
        have hin : nam ∈ namedUpTo nm g.val := by
          by_contra h; exact absurd (bv.mpr h) (by simp)
        constructor
        · intro e; cases e
        · intro hall
          have sub := namedUpTo_sublist nm (show g.val + 1 ≤ count by omega)
          rw [hnext] at sub
          have := sub.nodup hall
          rw [List.nodup_append] at this
          exact absurd rfl (this.2.2 nam hin nam (by simp))
  · have : g.val = count := by have : ¬ g.val < c.val := by scalar_tac
                               omega
    simp only [hl, ite_false]
    refine ⟨_, _, rfl, ?_⟩
    rw [← this]; simp [hnd]
termination_by g => count - g.val
decreasing_by all_goals (simp_wf; simp at g1v; omega)

/-- **The name table.** `index` adds every named group, in order, and accepts exactly when the
named groups' names are distinct. -/
theorem index_spec {T0 T1 : Type} (PI : scenario.compile.plan.Plan T0)
    (NI : scenario.compile.plan.Names T1) (plan : T0) {count : Nat} {nm : Nat → Option String}
    {hs : Nat → Slice U64} {al : Nat → Option days_executor.image.CollectiveAlgorithm}
    {af : Nat → Slice String} {cts : Nat → Bool} (hP : PlanAnswers PI plan count nm hs al af cts)
    {R : T1 → List String → Prop} (hN : NamesOk NI nm R) (t : T1) (hR : R t []) :
    ∃ r t', scenario.compile.plan.index PI NI plan t = ok (r, t') ∧
      (r = .Ok () ↔ (namedUpTo nm count).Nodup) := by
  unfold scenario.compile.plan.index
  exact index_loop_spec PI NI plan hP hN 0#usize t (by simp) (by simpa [namedUpTo] using hR)
    (by simp [namedUpTo])

/-- The rules group `g` meets: its `after` list, its hosts and where it starts. -/
def RulesAt (F : String → Option scenario.compile.groups.Found) (hs : Nat → Slice U64)
    (al : Nat → Option days_executor.image.CollectiveAlgorithm) (af : Nat → Slice String)
    (cts : Nat → Bool) (g : Nat) : Prop :=
  GroupRules (cts g) F (af g).val (ulist (hs g).val)
    ((ulist (hs g).val).take (if cts g then (hs g).val.length else startCount (al g) (hs g).val.length)) (al g).isSome

/-- Some named group among the first `k` lists another. -/
def EdgesUpTo (nm : Nat → Option String) (af : Nat → Slice String) (k : Nat) : Prop :=
  ∃ g < k, (nm g).isSome ∧ (af g).val ≠ []

theorem check_all_loop_spec {T0 T1 : Type} (PI : scenario.compile.plan.Plan T0)
    (LI : scenario.compile.groups.Lookup T1) (plan : T0) (lookup : T1) {count : Nat}
    {nm : Nat → Option String} {hs : Nat → Slice U64}
    {al : Nat → Option days_executor.image.CollectiveAlgorithm} {af : Nat → Slice String}
    {cts : Nat → Bool} (hP : PlanAnswers PI plan count nm hs al af cts)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (hne : ∀ g < count, 0 < (hs g).val.length) :
    ∀ (g : Usize) (edges : Bool), g.val ≤ count → (∀ g' < g.val, RulesAt F hs al af cts g') →
      (edges = true ↔ EdgesUpTo nm af g.val) →
      ∃ r, scenario.compile.plan.check_all_loop PI LI plan lookup edges g = ok r ∧
        ((∃ e, r = .Ok e) ↔ ∀ g' < count, RulesAt F hs al af cts g') ∧
        ∀ e, r = .Ok e → (e = true ↔ EdgesUpTo nm af count) := by
  intro g edges hg hrules hedges
  rw [scenario.compile.plan.check_all_loop.eq_def]
  obtain ⟨c, hc, cv⟩ := hP.size
  simp only [hc, bind_ok]
  by_cases hl : g < c
  · have hl' : g.val < count := by rw [← cv]; scalar_tac
    simp only [hl, ite_true, hP.after g hl', hP.hosts g hl', hP.algorithm g hl', hP.rendezvous g hl', bind_ok]
    obtain ⟨r, hr, rv⟩ := check_spec LI lookup F hL (hs g.val) (al g.val) (af g.val) (cts g.val) (hne _ hl')
    simp only [hr, bind_ok]
    cases r with
    | Err u =>
      refine ⟨_, rfl, ?_, fun e h => by cases h⟩
      constructor
      · rintro ⟨e, h⟩; cases h
      · intro hall
        have := rv.mpr (hall g.val hl')
        cases this
    | Ok u =>
      have hg' : RulesAt F hs al af cts g.val := rv.mp (by cases u; rfl)
      simp only [hP.named g hl', bind_ok]
      obtain ⟨g1, hg1, g1v⟩ := success (Usize.add_spec (x := g) (y := 1#usize) (by
        have := c.hmax; scalar_tac))
      have g1e : g1.val = g.val + 1 := by simpa using g1v
      have hrules' : ∀ g' < g1.val, RulesAt F hs al af cts g' := by
        intro g' h'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (g1e ▸ h') with h | h
        · exact hrules g' h
        · subst h; exact hg'
      have step : ∀ e1 : Bool, (e1 = true ↔ EdgesUpTo nm af (g.val + 1)) →
          ∃ r, scenario.compile.plan.check_all_loop PI LI plan lookup e1 g1 = ok r ∧
            ((∃ e, r = .Ok e) ↔ ∀ g' < count, RulesAt F hs al af cts g') ∧
            ∀ e, r = .Ok e → (e = true ↔ EdgesUpTo nm af count) := by
        intro e1 he1
        exact check_all_loop_spec PI LI plan lookup hP F hL hne g1 e1 (by omega) hrules'
          (by rw [g1e]; exact he1)
      have esucc : EdgesUpTo nm af (g.val + 1) ↔
          EdgesUpTo nm af g.val ∨ ((nm g.val).isSome ∧ (af g.val).val ≠ []) := by
        constructor
        · rintro ⟨g', h', h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h | h
          · exact Or.inl ⟨g', h, h1, h2⟩
          · subst h; exact Or.inr ⟨h1, h2⟩
        · rintro (⟨g', h', h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨g', by omega, h1, h2⟩
          · exact ⟨g.val, by omega, h1, h2⟩
      cases hn : nm g.val with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false,
          hg1, bind_ok]
        apply step edges
        rw [esucc, hedges, hn]; simp
      | some nam =>
        simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
        have hemp := core.slice.Slice.is_empty_spec (af g.val)
        obtain ⟨b, hb, bv⟩ := success hemp
        simp only [hb, bind_ok]
        by_cases hbt : b = true
        · simp only [hbt, ite_true, bind_ok, hg1]
          apply step edges
          rw [esucc, hedges, hn]
          have : (af g.val).val = [] := by
            have := bv; simp [hbt] at this; simpa [Slice.len, Slice.length] using this
          simp [this]
        · have hbf : b = false := by simpa using hbt
          simp only [hbf, Bool.false_eq_true, ite_false, bind_ok, hg1]
          apply step true
          have : (af g.val).val ≠ [] := by
            have := bv; simp [hbf] at this; intro e; apply this; simp [Slice.len, Slice.length, e]
          rw [esucc, hn]; simp [this]
  · have : g.val = count := by have : ¬ g.val < c.val := by scalar_tac
                               omega
    simp only [hl, ite_false]
    refine ⟨_, rfl, ⟨fun _ g' h => hrules g' (by omega), fun _ => ⟨edges, rfl⟩⟩, ?_⟩
    intro e he; cases he; rw [← this]; exact hedges
termination_by g => count - g.val
decreasing_by simp_wf; omega

/-- **The `after` rules of every group.** `check_all` accepts exactly when every group's list
meets the rules, and then reports whether a named group lists another. -/
theorem check_all_spec {T0 T1 : Type} (PI : scenario.compile.plan.Plan T0)
    (LI : scenario.compile.groups.Lookup T1) (plan : T0) (lookup : T1) {count : Nat}
    {nm : Nat → Option String} {hs : Nat → Slice U64}
    {al : Nat → Option days_executor.image.CollectiveAlgorithm} {af : Nat → Slice String}
    {cts : Nat → Bool} (hP : PlanAnswers PI plan count nm hs al af cts)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (hne : ∀ g < count, 0 < (hs g).val.length) :
    ∃ r, scenario.compile.plan.check_all PI LI plan lookup = ok r ∧
      ((∃ e, r = .Ok e) ↔ ∀ g < count, RulesAt F hs al af cts g) ∧
      ∀ e, r = .Ok e → (e = true ↔ EdgesUpTo nm af count) := by
  unfold scenario.compile.plan.check_all
  exact check_all_loop_spec PI LI plan lookup hP F hL hne 0#usize false (by simp)
    (by simp) (by simp [EdgesUpTo])

end CollectiveProof

/-! ## Resolution against the specification -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- The table describes the groups `Q`, one per table index: group `g` is `Q[g]`, named exactly
when `named g` (an unnamed collective has no name), with its hosts, `after` list, kind and where
it starts. -/
def Describes (Q : List Group) (named : Nat → Bool) (count : Nat) (nm : Nat → Option String)
    (hs : Nat → Slice U64) (al : Nat → Option days_executor.image.CollectiveAlgorithm)
    (af : Nat → Slice String) : Prop :=
  Q.length = count ∧ ∀ g < count, ∃ q, Q[g]? = some q ∧
    nm g = (if named g then some q.name else none) ∧
    ulist (hs g).val = q.entryHosts ∧ (af g).val = q.after ∧ (al g).isSome = !q.isCompute ∧
    q.starts = q.entryHosts.take (startCount (al g) (hs g).val.length)

/-- The specification plan: the named groups, in order. Only they can be listed. -/
def namedOf (Q : List Group) (named : Nat → Bool) : Plan :=
  (List.range Q.length).filterMap fun g => if named g then Q[g]? else none

theorem mem_namedOf {Q : List Group} {named : Nat → Bool} {q : Group} :
    q ∈ namedOf Q named ↔ ∃ g < Q.length, named g = true ∧ Q[g]? = some q := by
  unfold namedOf
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨g, hg, h⟩
    by_cases hn : named g = true
    · exact ⟨g, hg, hn, by simpa [hn] using h⟩
    · simp [hn] at h
  · rintro ⟨g, hg, hn, h⟩
    exact ⟨g, hg, by simp [hn, h]⟩

/-- The `after` list of the group named `nm`. -/
def aftOf (P : Plan) (nm : String) : List String := ((find P nm).map (·.after)).getD []

theorem find_self {P : Plan} (hu : (P.map (·.name)).Nodup) {q : Group} (hq : q ∈ P) :
    find P q.name = some q := by
  induction P with
  | nil => cases hq
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hu
    unfold find at ih ⊢
    rcases List.mem_cons.mp hq with rfl | h
    · simp
    · have hne : a.name ≠ q.name := fun e => hu.1 ⟨q, h, e.symm⟩
      simp [List.find?_cons, hne, ih hu.2 h]

theorem find_mem' {P : Plan} {nm : String} {q : Group} (h : find P nm = some q) :
    q ∈ P ∧ q.name = nm := by
  unfold find at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem namedUpTo_named {Q : List Group} {named : Nat → Bool} {count : Nat}
    {nm : Nat → Option String} (hlen : Q.length = count)
    (hnm : ∀ g < count, ∃ q, Q[g]? = some q ∧ nm g = (if named g then some q.name else none)) :
    namedUpTo nm count = (namedOf Q named).map (·.name) := by
  unfold namedUpTo namedOf
  rw [List.map_filterMap, hlen]
  apply List.filterMap_congr
  intro g hg
  rw [List.mem_range] at hg
  obtain ⟨q, hq, hn⟩ := hnm g hg
  rw [hn, hq]
  cases named g <;> simp

/-- **Resolution decides admissibility.** For a table that describes the groups `Q` (named or
not), a lookup that answers for the named plan `P = namedOf Q named`, and the cycle check's graph
over `P`'s names in a list `ns`, the shipped resolution (`index`, `check_all`, then `acyclic` when
a named group lists another) accepts exactly when `P` is admissible and every unnamed group's
`after` list meets the rules against `P`. An unnamed collective cannot be listed, so it is not a
node of the cycle check. -/
theorem resolution_admissible {T0 T1 T2 T3 : Type} (PI : scenario.compile.plan.Plan T0)
    (NI : scenario.compile.plan.Names T1) (LI : scenario.compile.groups.Lookup T2)
    (GI : scenario.compile.groups.Graph T3) (plan : T0) (names : T1) (lookup : T2) (graph : T3)
    {Q : List Group} {named : Nat → Bool} {count : Nat} {nm : Nat → Option String}
    {hs : Nat → Slice U64} {al : Nat → Option days_executor.image.CollectiveAlgorithm}
    {af : Nat → Slice String}
    (hP : PlanAnswers PI plan count nm hs al af (fun _ => false)) (hD : Describes Q named count nm hs al af)
    {R : T1 → List String → Prop} (hN : NamesOk NI nm R) (hR : R names [])
    {F : String → Option scenario.compile.groups.Found} (hL : LookupOk LI lookup F)
    (hM : FMatches F (namedOf Q named)) (hne : ∀ g < count, 0 < (hs g).val.length)
    (ns : List String) (hns : ∀ x, x ∈ ns ↔ x ∈ (namedOf Q named).map (·.name)) (hnsnd : ns.Nodup)
    (hG : GraphOk GI graph ns.length (fun u => (aftOf (namedOf Q named) ns[u]!).length)
      (fun u c => ns.idxOf ((aftOf (namedOf Q named) ns[u]!)[c]!))) :
    ∃ r1 t' r2 r3, scenario.compile.plan.index PI NI plan names = ok (r1, t') ∧
      scenario.compile.plan.check_all PI LI plan lookup = ok r2 ∧
      scenario.compile.groups.acyclic GI graph = ok r3 ∧
      ((r1 = .Ok () ∧ ∃ e, r2 = .Ok e ∧ (e = true → r3 = .Ok ())) ↔
        Admissible (namedOf Q named) ∧
          ∀ g < count, named g = false → ∀ q, Q[g]? = some q → Follows (namedOf Q named) q) := by
  obtain ⟨hlen, hq⟩ := hD
  set P := namedOf Q named with hPdef
  obtain ⟨r1, t', h1, v1⟩ := index_spec PI NI plan hP hN names hR
  obtain ⟨r2, h2, v2, e2⟩ := check_all_spec PI LI plan lookup hP F hL hne
  obtain ⟨r3, h3, v3, -⟩ := acyclic_spec GI graph _ _ _ hG
  refine ⟨r1, t', r2, r3, h1, h2, h3, ?_⟩
  have hnames : namedUpTo nm count = P.map (·.name) :=
    namedUpTo_named hlen (fun g hg => by
      obtain ⟨q, a, b, -⟩ := hq g hg; exact ⟨q, a, b⟩)
  rw [hnames] at v1
  -- Per group, named or not: the shipped rules are the documented ones against `P`.
  have rules : ∀ g < count, ∀ q, Q[g]? = some q → (RulesAt F hs al af (fun _ => false) g ↔ Follows P q) := by
    intro g hg q hpq
    obtain ⟨q', hq', -, hh, ha, hc, hst⟩ := hq g hg
    rw [hpq] at hq'; cases hq'
    simp only [RulesAt, Bool.false_eq_true, ↓reduceIte]
    rw [hh, ha]
    have hk : 1 ≤ startCount (al g) (hs g).val.length := by
      have := hne g hg
      cases h : al g with
      | none => simp [startCount]; omega
      | some a => cases a <;> simp [startCount] <;> omega
    exact rules_iff_follows hM q _ hk (by
      rw [← hh]; simp only [ulist, ne_eq, List.map_eq_nil_iff]
      exact List.ne_nil_of_length_pos (hne g hg)) hst _ (by rw [hc])
  have follows : (∀ g < count, RulesAt F hs al af (fun _ => false) g) ↔ (∀ q ∈ P, Follows P q) ∧
      ∀ g < count, named g = false → ∀ q, Q[g]? = some q → Follows P q := by
    constructor
    · intro h
      refine ⟨fun q hqP => ?_, fun g hg _ q hpq => (rules g hg q hpq).mp (h g hg)⟩
      obtain ⟨g, hg, -, hpq⟩ := mem_namedOf.mp hqP
      exact (rules g (by omega) q hpq).mp (h g (by omega))
    · rintro ⟨hn, hu⟩ g hg
      obtain ⟨q, hpq, -⟩ := hq g hg
      cases hng : named g with
      | true => exact (rules g hg q hpq).mpr (hn q (mem_namedOf.mpr ⟨g, by omega, hng, hpq⟩))
      | false => exact (rules g hg q hpq).mpr (hu g hg hng q hpq)
  have edges : EdgesUpTo nm af count ↔ ∃ q ∈ P, q.after ≠ [] := by
    constructor
    · rintro ⟨g, hg, hsome, hne'⟩
      obtain ⟨q, hpq, hn, -, ha, -⟩ := hq g hg
      cases hng : named g with
      | false => rw [hng] at hn; simp [hn] at hsome
      | true =>
        exact ⟨q, mem_namedOf.mpr ⟨g, by omega, hng, hpq⟩, by rw [← ha]; exact hne'⟩
    · rintro ⟨q, hqP, hqa⟩
      obtain ⟨g, hg, hng, hpg⟩ := mem_namedOf.mp hqP
      obtain ⟨q', hpq, hn, -, ha, -⟩ := hq g (by omega)
      rw [hpg] at hpq; cases hpq
      exact ⟨g, by omega, by simp [hn, hng], by rw [ha]; exact hqa⟩
  -- The cycle check over the names is the plan's depth condition.
  have closedNames : (P.map (·.name)).Nodup → (∀ q ∈ P, Follows P q) →
      ∀ x ∈ ns, ∀ y ∈ aftOf P x, y ∈ ns := by
    intro hu hf x hx y hy
    rw [hns] at hx
    obtain ⟨q, hqP, rfl⟩ := List.mem_map.mp hx
    rw [aftOf, find_self hu hqP] at hy
    obtain ⟨q', hq', -⟩ := (hf q hqP).known y hy
    obtain ⟨hm, hnmq⟩ := find_mem' hq'
    rw [hns]; exact List.mem_map.mpr ⟨q', hm, hnmq⟩
  have acyc : (P.map (·.name)).Nodup → (∀ q ∈ P, Follows P q) →
      (Acyclic ns.length (edgesOf (fun u => (aftOf P ns[u]!).length)
        (fun u c => ns.idxOf ((aftOf P ns[u]!)[c]!))) ↔
       ∃ depth : String → Nat, ∀ g ∈ P, ∀ x ∈ g.after, depth x < depth g.name) := by
    intro hu hf
    constructor
    · intro hA
      obtain ⟨depth, hd⟩ := acyclic_names ns (aftOf P) (closedNames hu hf) hA
      refine ⟨depth, fun g hg x hx => ?_⟩
      have hgn : g.name ∈ ns := (hns _).mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
      exact hd g.name hgn x (by rw [aftOf, find_self hu hg]; exact hx)
    · rintro ⟨depth, hd⟩
      refine ⟨fun u => depth ns[u]!, fun u hu' v hv => ?_⟩
      obtain ⟨c, hc, rfl⟩ := mem_edgesOf.mp hv
      have hun : ns[u]! ∈ ns := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu']
      obtain ⟨q, hqP, hqn⟩ := List.mem_map.mp ((hns _).mp hun)
      have haft : aftOf P ns[u]! = q.after := by rw [← hqn, aftOf, find_self hu hqP]; rfl
      rw [haft] at hc ⊢
      have hx : q.after[c]! ∈ q.after := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      have hxn : q.after[c]! ∈ ns := closedNames hu hf _ hun _ (by rw [haft]; exact hx)
      have : ns[ns.idxOf q.after[c]!]! = q.after[c]! := by
        generalize q.after[c]! = x at hxn ⊢
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hxn), Option.getD_some,
          List.getElem_idxOf]
      show depth ns[ns.idxOf q.after[c]!]! < depth ns[u]!
      rw [this, ← hqn]
      exact hd q hqP _ hx
  constructor
  · rintro ⟨hr1, e, hr2, hr3⟩
    have hu := v1.mp hr1
    obtain ⟨hf, hun⟩ := follows.mp (v2.mp ⟨e, hr2⟩)
    refine ⟨⟨hu, hf, ?_⟩, hun⟩
    cases he : e with
    | true => exact (acyc hu hf).mp (v3.mp (hr3 he))
    | false =>
      have none : ¬ ∃ q ∈ P, q.after ≠ [] := fun h => by
        have := (e2 e hr2).mpr (edges.mpr h); rw [he] at this; cases this
      refine ⟨fun _ => 0, fun g hg x hx => absurd ⟨g, hg, ?_⟩ none⟩
      intro h; rw [h] at hx; cases hx
  · rintro ⟨hA, hun⟩
    refine ⟨v1.mpr hA.unique, ?_⟩
    obtain ⟨e, hr2⟩ := v2.mpr (follows.mpr ⟨hA.follows, hun⟩)
    exact ⟨e, hr2, fun _ => v3.mpr ((acyc hA.unique hA.follows).mpr hA.acyclic)⟩

/-! ## Unnamed dependents -/

theorem find_append_of_some {P : Plan} {q : Group} {nm : String} {r : Group}
    (h : find P nm = some r) : find (P ++ [q]) nm = some r := by
  unfold find at h ⊢
  rw [List.find?_append, h]; rfl

/-- **An unnamed dependent joins an admissible plan.** Naming a group whose `after` list meets
the rules with a name no group uses or lists keeps the plan admissible. The entry theorems
work directly with `Follows P q`, so they do not require this extension. -/
theorem admissible_extend {P : Plan} {q : Group} (hA : Admissible P) (hq : Follows P q)
    (hfresh : q.name ∉ P.map (·.name)) (hunlisted : ∀ g ∈ P, q.name ∉ g.after) :
    Admissible (P ++ [q]) := by
  have hfind : ∀ g, Follows P g → Follows (P ++ [q]) g := by
    intro g hg
    refine ⟨hg.once, fun nm hm => ?_, fun nm hm r hr => ?_, fun hne h hh => ?_, fun hc hne => ?_⟩
    · obtain ⟨r, hr, hrn⟩ := hg.known nm hm
      exact ⟨r, find_append_of_some hr, hrn⟩
    · obtain ⟨r', hr', -⟩ := hg.known nm hm
      rw [find_append_of_some hr'] at hr
      obtain rfl := Option.some.inj hr
      exact hg.meets nm hm _ hr'
    · obtain ⟨nm, hm, r, hr, hin⟩ := hg.covers hne h hh
      exact ⟨nm, hm, r, find_append_of_some hr, hin⟩
    · obtain ⟨nm, hm, r, hr, hcr⟩ := hg.gated hc hne
      exact ⟨nm, hm, r, find_append_of_some hr, hcr⟩
  obtain ⟨depth, hd⟩ := hA.acyclic
  refine ⟨?_, fun g hg => ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨hA.unique, List.nodup_singleton _, fun a ha b hb e => by
      simp at hb; subst hb; subst e; exact hfresh ha⟩
  · rcases List.mem_append.mp hg with h | h
    · exact hfind g (hA.follows g h)
    · simp at h; subst h; exact hfind g hq
  · refine ⟨fun x => if x = q.name then 1 + (q.after.map depth).sum else depth x,
      fun g hg x hx => ?_⟩
    have hxn : x ≠ q.name := by
      rcases List.mem_append.mp hg with h | h
      · intro e; subst e; exact hunlisted g h hx
      · simp at h; subst h
        obtain ⟨r, hr, -⟩ := hq.known x hx
        obtain ⟨hrP, hrn⟩ := find_mem' hr
        intro e; apply hfresh; rw [← e, ← hrn]; exact List.mem_map.mpr ⟨r, hrP, rfl⟩
    rcases List.mem_append.mp hg with h | h
    · have hgn : g.name ≠ q.name := fun e => hfresh (e ▸ List.mem_map.mpr ⟨g, h, rfl⟩)
      simp only [hxn, hgn, if_false]
      exact hd g h x hx
    · simp at h; subst h
      simp only [hxn, if_false, if_true]
      have := List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩ : depth x ∈ g.after.map depth)
      omega

end CollectiveProof
