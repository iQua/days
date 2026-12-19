import Proof.Pfc.Scope

/-! Connect the independent subset test to elimination of any free
vertex and to a rank that strictly increases along every edge. -/

namespace PfcControl.Scope

variable {vs xs : List Vertex} {g : Graph} {v : Vertex}

def Free (vs : List Vertex) (g : Graph) (v : Vertex) : Prop :=
  ∀ a ∈ vs, g a v = false

private theorem contained (h : xs ∈ subsets vs) : xs ⊆ vs := by
  induction vs generalizing xs with
  | nil => simp [subsets] at h; simp [h]
  | cons v vs ih =>
    rw [subsets, List.mem_append] at h
    rcases h with sub | mem
    · exact fun _ m => List.mem_cons_of_mem _ (ih sub m)
    · obtain ⟨ys, sub, rfl⟩ := List.mem_map.mp mem
      exact List.cons_subset_cons _ (ih sub)

private theorem filtered (vs : List Vertex) (p : Vertex → Bool) :
    vs.filter p ∈ subsets vs := by
  induction vs with
  | nil => simp [subsets]
  | cons v vs ih =>
    rw [subsets, List.mem_append, List.filter_cons]
    split
    · exact .inr (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact .inl ih

theorem rule : accepts vs g ↔
    ∀ xs : List Vertex, xs ⊆ vs → xs ≠ [] → ∃ v ∈ xs, Free xs g v := by
  simp only [accepts, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
    Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true, Free]
  constructor
  · intro h xs subset ne
    have same (a : Vertex) : a ∈ vs.filter (· ∈ xs) ↔ a ∈ xs := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun m => ⟨subset m, m⟩⟩
    rcases h _ (filtered vs (· ∈ xs)) with nil | ⟨v, mem, zero⟩
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs ne
      exact (List.not_mem_nil (nil ▸ (same a).mpr ha)).elim
    · exact ⟨v, (same v).mp mem, fun a ha => zero a ((same a).mpr ha)⟩
  · intro h xs member
    by_cases ne : xs = []
    · exact .inl ne
    · exact .inr (h xs (contained member) ne)

theorem accepts_erase (member : v ∈ vs) (free : Free vs g v) :
    accepts vs g ↔ accepts (vs.erase v) g := by
  rw [rule, rule]
  constructor
  · exact fun h xs sub => h xs (List.Subset.trans sub (List.erase_subset ..))
  · intro h xs sub ne
    by_cases present : v ∈ xs
    · exact ⟨v, present, fun a m => free a (sub m)⟩
    · exact h xs (fun a m => (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr (sub m)) ne

theorem Ranked.accepted (ranked : Ranked vs g) : accepts vs g := by
  obtain ⟨rank, increases⟩ := ranked
  apply rule.mpr
  intro xs sub ne
  cases m : (xs.map rank).min? with
  | none => simp [List.min?_eq_none_iff, ne] at m
  | some n =>
    obtain ⟨hit, least⟩ := List.min?_eq_some_iff.mp m
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hit
    refine ⟨b, hb, ?_⟩
    intro a ha
    have lower := least (rank a) (List.mem_map_of_mem ha)
    exact Bool.eq_false_iff.mpr fun edge => Nat.not_lt.mpr lower (increases _ (sub ha) _ (sub hb) edge)

theorem ranked_iff {vs : List Vertex} : accepts vs g ↔ Ranked vs g := by
  refine ⟨?_, Ranked.accepted⟩
  intro yes
  by_cases ne : vs = []
  · exact ⟨fun _ => 0, by simp [ne]⟩
  obtain ⟨v, member, free⟩ := rule.mp yes vs (by exact fun _ h => h) ne
  have shorter : (vs.erase v).length < vs.length := by
    rw [List.length_erase_of_mem member]
    have : 0 < vs.length := List.length_pos_iff.mpr ne
    omega
  obtain ⟨rank, rises⟩ := (ranked_iff (vs := vs.erase v)).mp ((accepts_erase member free).mp yes)
  refine ⟨fun a => if a = v then 0 else rank a + 1, ?_⟩
  intro a ha b hb edge
  have bv : b ≠ v := by rintro rfl; simp [free _ ha] at edge
  dsimp only
  rw [ite_eq_right bv]
  split
  · omega
  · rename_i av
    exact Nat.succ_lt_succ (rises _ ((List.mem_erase_of_ne av).mpr ha)
      _ ((List.mem_erase_of_ne bv).mpr hb) edge)
termination_by vs.length

end PfcControl.Scope
