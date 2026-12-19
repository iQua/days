import Proof.Rail.Select

/-! Every link of a SimAI route is a link of the built fabric: a GPU attachment or an ASW–PSW
cable, in either direction. -/

namespace RailProof

open RailSpec

/-- A directed physical link of the fabric: an attachment or a cable, either way. -/
def Wired (f : Fabric) : Node × Node → Prop
  | (.host g, .switch s) => (g, s) ∈ f.attachments
  | (.switch s, .host g) => (g, s) ∈ f.attachments
  | (.switch a, .switch b) => (a, b) ∈ f.cables ∨ (b, a) ∈ f.cables
  | (.host _, .host _) => False

private theorem attached (f : Fabric) (g : Nat) (hg : g < f.gpus) :
    (g, f.aswOf g) ∈ f.attachments := by
  simp only [Fabric.attachments, List.mem_map, List.mem_range]
  exact ⟨g, hg, rfl⟩

private theorem cabled (f : Fabric) (a j : Nat) (ha : a < f.asws) (hj : j < f.psws) :
    (a, f.asws + j) ∈ f.cables := by
  simp only [Fabric.cables, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨a, ha, j, hj, rfl⟩

private theorem pick_lt (f : Fabric) (hq : 0 < f.psws) (s : Nat) (words : List Nat) :
    ∃ j, j < f.psws ∧ f.pick s words = f.asws + j :=
  ⟨_, by omega, pick_eq f hq s words⟩

/-- Every link of a message's data route belongs to the fabric. -/
theorem data_valid (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw)
    (hq : 0 < f.psws) (src dst k : Nat) (hs : src < f.gpus) (hd : dst < f.gpus) :
    ∀ l ∈ RailSpec.links src dst (f.dataPath src dst k), Wired f l := by
  have ia := aswOf_lt f hp hn src hs
  have ib := aswOf_lt f hp hn dst hd
  intro l hl
  simp only [Fabric.dataPath] at hl
  by_cases e : f.aswOf src = f.aswOf dst
  · simp only [e, ↓reduceIte] at hl
    simp [RailSpec.links, hops] at hl
    rcases hl with rfl | rfl
    · show (src, f.aswOf dst) ∈ f.attachments
      rw [← e]; exact attached f src hs
    · exact attached f dst hd
  · simp only [e, ↓reduceIte] at hl
    obtain ⟨j, hj, pj⟩ := pick_lt f hq (f.aswOf src)
      [nodeIp src, nodeIp dst, sport k ||| (dport <<< 16)]
    rw [pj] at hl
    simp [RailSpec.links, hops] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact attached f src hs
    · exact Or.inl (cabled f _ _ ia hj)
    · exact Or.inr (cabled f _ _ ib hj)
    · exact attached f dst hd

/-- Every link of the ACK or NACK route of a message belongs to the fabric. -/
theorem feedback_valid (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw)
    (hq : 0 < f.psws) (src dst k : Nat) (hs : src < f.gpus) (hd : dst < f.gpus) :
    ∀ l ∈ RailSpec.links dst src (f.feedbackPath src dst k), Wired f l := by
  have ia := aswOf_lt f hp hn src hs
  have ib := aswOf_lt f hp hn dst hd
  intro l hl
  simp only [Fabric.feedbackPath] at hl
  by_cases e : f.aswOf src = f.aswOf dst
  · simp only [e, ↓reduceIte] at hl
    simp [RailSpec.links, hops] at hl
    rcases hl with rfl | rfl
    · exact attached f dst hd
    · show (src, f.aswOf dst) ∈ f.attachments
      rw [← e]; exact attached f src hs
  · simp only [e, ↓reduceIte] at hl
    obtain ⟨j, hj, pj⟩ := pick_lt f hq (f.aswOf dst)
      [nodeIp dst, nodeIp src, dport ||| (sport k <<< 16)]
    rw [pj] at hl
    simp [RailSpec.links, hops] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact attached f dst hd
    · exact Or.inl (cabled f _ _ ib hj)
    · exact Or.inr (cabled f _ _ ia hj)
    · exact attached f src hs

/-- Every link of every route of a workload belongs to the fabric. -/
theorem routes_valid (f : Fabric) (hp : 0 < f.perServer) (hn : 0 < f.nicsPerAsw)
    (hq : 0 < f.psws) :
    ∀ (msgs : List (Option (Nat × Nat))) (T : Counts) rs T', f.routes T msgs = some (rs, T') →
      ∀ r ∈ rs, (∀ l ∈ r.1, Wired f l) ∧ ∀ l ∈ r.2, Wired f l
  | [], T, rs, T', h => by
    simp only [Fabric.routes, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | none :: rest, T, rs, T', h => by
    simp only [Fabric.routes] at h
    cases e : f.routes T rest with
    | none => simp [e] at h
    | some res =>
      obtain ⟨rs', T''⟩ := res
      simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact routes_valid f hp hn hq rest T rs' T'' e r hr
  | some (src, dst) :: rest, T, rs, T', h => by
    simp only [Fabric.routes] at h
    split at h
    · rename_i inside
      cases e : f.routes (T.bump (src, dst)) rest with
      | none => simp [e] at h
      | some res =>
        obtain ⟨rs', T''⟩ := res
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨data_valid f hp hn hq src dst _ inside.1 inside.2,
            feedback_valid f hp hn hq src dst _ inside.1 inside.2⟩
        · exact routes_valid f hp hn hq rest _ rs' T'' e r hr
    · simp at h

end RailProof
