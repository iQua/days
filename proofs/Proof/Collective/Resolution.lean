import Proof.Collective.Acyclic

/-! Stage-group resolution against the specification: `groups::check` decides
`DependencySpec.Follows` for every dependent of an admitted plan, and `groups::acyclic` decides
that the plan's `after` lists form no cycle. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

/-- How many hosts a dependent starts at: a send/recv at its sender, every other group at all. -/
def startCount : Option days_executor.image.CollectiveAlgorithm → Nat → Nat
  | some .SendRecv, _ => 1
  | _, n => n

theorem check_spec {T : Type} (LI : scenario.compile.groups.Lookup T) (lookup : T)
    (F : String → Option scenario.compile.groups.Found) (hL : LookupOk LI lookup F)
    (hosts : Slice U64) (alg : Option days_executor.image.CollectiveAlgorithm)
    (names : Slice String) (rendezvous : Bool) (hne : 0 < hosts.val.length) :
    ∃ r, scenario.compile.groups.check LI lookup hosts alg names rendezvous = ok r ∧
      (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val)
        ((ulist hosts.val).take (if rendezvous then hosts.val.length else startCount alg hosts.val.length)) alg.isSome) := by
  unfold scenario.compile.groups.check
  have hle : (if rendezvous then hosts.val.length else startCount alg hosts.val.length) ≤ hosts.val.length := by
    split
    · exact le_rfl
    cases alg with
    | none => simp [startCount]
    | some a => cases a <;> simp [startCount] <;> omega
  have tail : ∀ (cnt : Usize) (coll : Bool), cnt.val = (if rendezvous then hosts.val.length else startCount alg hosts.val.length) →
      coll = alg.isSome →
      ∃ r, (do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
          hosts { «end» := cnt }
        scenario.compile.groups.dependent LI lookup (hosts, s) names coll rendezvous) = ok r ∧
      (r = .Ok () ↔ GroupRules rendezvous F names.val (ulist hosts.val)
        ((ulist hosts.val).take (if rendezvous then hosts.val.length else startCount alg hosts.val.length)) alg.isSome) := by
    intro cnt coll cv collv
    obtain ⟨s, hs, sv, -⟩ := success (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := cnt } hosts (by simp [Slice.length]; omega))
    simp only [core.slice.index.Slice.index, hs, bind_ok]
    obtain ⟨r, hr, rv⟩ := dependent_spec LI lookup F hL names coll rendezvous hosts s
    refine ⟨r, hr, ?_⟩
    rw [rv, collv]
    have : ulist s.val = (ulist hosts.val).take (if rendezvous then hosts.val.length else startCount alg hosts.val.length) := by
      rw [sv, ← cv]; simp [ulist, List.slice, List.map_take]
    rw [this]
  cases alg with
  | none =>
    simp only [bind_ok, uncurry_apply_pair]
    exact tail _ _ (by simp [startCount, Slice.len]) rfl
  | some a =>
    cases a <;> cases rendezvous <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
      exact tail _ _ (by simp [startCount, Slice.len]) rfl

/-- The lookup's model `F` answers for the plan's groups: the same names, hosts, kinds and rank
rule. -/
def FMatches (F : String → Option scenario.compile.groups.Found) (P : Plan) : Prop :=
  ∀ nm, (F nm = none ↔ find P nm = none) ∧
    ∀ f q, F nm = some f → find P nm = some q →
      theirsOf f = q.hosts ∧ isComputeFound f = q.isCompute ∧
        (staged f ↔ ∀ n, q.ranks = some n → 2 ≤ n)

theorem some_of_find {F : String → Option scenario.compile.groups.Found} {P : Plan}
    (hM : FMatches F P) {nm : String} {q : Group} (hq : find P nm = some q) :
    ∃ f, F nm = some f := by
  cases h : F nm with
  | none => rw [(hM nm).1.mp h] at hq; cases hq
  | some f => exact ⟨f, rfl⟩

theorem find_of_some {F : String → Option scenario.compile.groups.Found} {P : Plan}
    (hM : FMatches F P) {nm : String} {f : scenario.compile.groups.Found} (hf : F nm = some f) :
    ∃ q, find P nm = some q := by
  cases h : find P nm with
  | none => rw [(hM nm).1.mpr h] at hf; cases hf
  | some q => exact ⟨q, rfl⟩

/-- **The `after` rules against the specification.** For a dependent that starts at the first
`k ≥ 1` of its hosts, the shipped rules (`Rules`, with their equal-list shortcut) hold exactly
when the documented ones do (`Follows`). -/
theorem rules_iff_follows {F : String → Option scenario.compile.groups.Found} {P : Plan}
    (hM : FMatches F P) (g : Group) (k : Nat) (hk : 1 ≤ k) (hne : g.entryHosts ≠ [])
    (hst : g.starts = g.entryHosts.take k) (coll : Bool) (hcoll : coll = !g.isCompute) :
    Rules F g.after g.entryHosts (g.entryHosts.take k) coll ↔ Follows P g := by
  have head : ∃ h, h ∈ g.entryHosts.take k ∧ h ∈ g.entryHosts := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨x, ?_, by rw [hx]; simp⟩
    rw [hx]; cases k with
    | zero => omega
    | succ k => simp
  have sub : ∀ h ∈ g.entryHosts.take k, h ∈ g.entryHosts := fun h hh => List.mem_of_mem_take hh
  rw [← hst] at head sub ⊢
  constructor
  · intro R
    refine ⟨R.once, ?_, ?_, ?_, ?_⟩
    · intro nm hm
      obtain ⟨f, hf, hs⟩ := R.known nm hm
      obtain ⟨q, hq⟩ := find_of_some hM hf
      exact ⟨q, hq, ((hM nm).2 f q hf hq).2.2.mp hs⟩
    · intro nm hm q hq
      obtain ⟨f, hf⟩ := some_of_find hM hq
      have e := ((hM nm).2 f q hf hq).1
      by_cases he : theirsOf f = g.entryHosts
      · obtain ⟨h, h1, h2⟩ := head; exact ⟨h, h1, by rw [← e, he]; exact h2⟩
      · obtain ⟨h, h1, h2⟩ := R.meets nm hm f hf he; exact ⟨h, h1, by rw [← e]; exact h2⟩
    · intro hne' h hh
      by_cases all : ∀ nm ∈ g.after, ∀ f, F nm = some f → theirsOf f ≠ g.entryHosts
      · obtain ⟨nm, hm, f, hf, hin⟩ := R.covers rfl hne' all h hh
        obtain ⟨q, hq⟩ := find_of_some hM hf
        exact ⟨nm, hm, q, hq, by rw [← ((hM nm).2 f q hf hq).1]; exact hin⟩
      · simp only [not_forall, not_not] at all
        obtain ⟨nm, hm, f, hf, he⟩ := all
        obtain ⟨q, hq⟩ := find_of_some hM hf
        exact ⟨nm, hm, q, hq, by rw [← ((hM nm).2 f q hf hq).1, he]; exact sub h hh⟩
    · intro hc hne'
      obtain ⟨nm, hm, f, hf, hcf⟩ := R.gated (by rw [hcoll, hc]; rfl) hne'
      obtain ⟨q, hq⟩ := find_of_some hM hf
      exact ⟨nm, hm, q, hq, by rw [← ((hM nm).2 f q hf hq).2.1]; exact hcf⟩
  · intro Fo
    refine ⟨Fo.once, ?_, ?_, ?_, ?_⟩
    · intro nm hm
      obtain ⟨q, hq, hr⟩ := Fo.known nm hm
      obtain ⟨f, hf⟩ := some_of_find hM hq
      exact ⟨f, hf, ((hM nm).2 f q hf hq).2.2.mpr hr⟩
    · intro nm hm f hf _
      obtain ⟨q, hq⟩ := find_of_some hM hf
      obtain ⟨h, h1, h2⟩ := Fo.meets nm hm q hq
      exact ⟨h, h1, by rw [((hM nm).2 f q hf hq).1]; exact h2⟩
    · intro _ hne' _ h hh
      obtain ⟨nm, hm, q, hq, hin⟩ := Fo.covers hne' h hh
      obtain ⟨f, hf⟩ := some_of_find hM hq
      exact ⟨nm, hm, f, hf, by rw [((hM nm).2 f q hf hq).1]; exact hin⟩
    · intro hc hne'
      obtain ⟨nm, hm, q, hq, hcq⟩ := Fo.gated (by
        cases h : g.isCompute <;> simp_all) hne'
      obtain ⟨f, hf⟩ := some_of_find hM hq
      exact ⟨nm, hm, f, hf, by rw [((hM nm).2 f q hf hq).2.1]; exact hcq⟩

/-- **No cycle, by name.** A depth on the groups' positions in name order that decreases along
the index edges gives a depth on names that decreases along every `after` edge. -/
theorem acyclic_names (names : List String) (aft : String → List String)
    (closed : ∀ nm ∈ names, ∀ x ∈ aft nm, x ∈ names)
    (hA : Acyclic names.length (edgesOf (fun u => (aft names[u]!).length)
      (fun u c => names.idxOf ((aft names[u]!)[c]!)))) :
    ∃ depth : String → Nat, ∀ nm ∈ names, ∀ x ∈ aft nm, depth x < depth nm := by
  obtain ⟨ρ, hρ⟩ := hA
  refine ⟨fun nm => ρ (names.idxOf nm), fun nm hm x hx => ?_⟩
  have hu : names.idxOf nm < names.length := List.idxOf_lt_length_of_mem hm
  have gnm : names[names.idxOf nm]! = nm := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
  apply hρ _ hu
  rw [mem_edgesOf]
  refine ⟨c, by rw [gnm]; exact hc, ?_⟩
  rw [gnm]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc]

end CollectiveProof
