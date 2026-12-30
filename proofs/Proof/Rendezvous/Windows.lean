import Proof.Rendezvous.Timing

/-! Identify the exact members of a merged list, independently of the order
in which several predecessor windows were added. -/

namespace RendezvousProof

open Aeneas.Std RendezvousSpec
open RustEndpoints.scenario.compile.rendezvous (Wait)

private def recent (c : Config) (A : List Atom) (t : RTask) (k i : Nat) : Bool :=
  A.all fun a => match a with
    | .message _ => true
    | .chunk l u => decide (l = k ∧ u = taskOf t u.index → u.index < i + width c t)

private theorem recent_iff {c : Config} {A : List Atom} {t : RTask} {k i : Nat} :
    recent c A t k i = true ↔ ∀ j, Atom.chunk k (taskOf t j) ∈ A → j < i + width c t := by
  rw [recent, List.all_eq_true]
  constructor
  · intro all j mem
    have h := all _ mem
    have idx : (taskOf t j).index = j := by cases t <;> rfl
    simpa only [idx, decide_eq_true_eq, and_self, true_implies, eq_self] using h
  · rintro near (m | ⟨l, u⟩) mem
    · rfl
    · apply decide_eq_true
      rintro ⟨rfl, e⟩
      exact near u.index (by rw [← e]; exact mem)

/-- The newest window on each connection, one slot wide for copies. -/
def retained (c : Config) (A : List Atom) : List Atom :=
  (A.filter fun a => match a with
    | .message _ => true
    | .chunk k (.cts i) => recent c A .Cts k i
    | .chunk k (.data i) => recent c A .Data k i
    | .chunk k (.copy i) => recent c A .Copy k i).dedup

private theorem in_range {t : RTask} {k i : Nat} {w : Wait}
    (mem : Atom.chunk k (taskOf t i) ∈ atomsOf w) :
    key w = .chunk k (taskOf t 0) ∧ i < last w ∧
      ∃ f e q, w = .Chunks t q f e ∧ f.val ≤ i := by
  cases w with
  | Message => simp [atomsOf] at mem
  | Chunks u q f e =>
    obtain ⟨j, h, eq⟩ := List.mem_map.1 mem
    obtain ⟨rfl, htask⟩ := Atom.chunk.inj eq
    obtain ⟨rfl, rfl⟩ := taskOf_inj htask
    obtain ⟨lo, hi⟩ := List.mem_range'_1.1 h
    exact ⟨rfl, by simp only [last]; omega, f, e, q, rfl, lo⟩

private theorem Merged.recent {c : Config} {A : List Atom} {v : List Wait} (m : Merged c v A)
    {t : RTask} {k i : Nat} (mem : Atom.chunk k (taskOf t i) ∈ v.flatMap atomsOf) :
    recent c A t k i = true := by
  obtain ⟨w, hw, hit⟩ := List.mem_flatMap.1 mem
  obtain ⟨kw, _, f, e, q, rfl, le⟩ := in_range hit
  have wide : f.val = e.val - width c t := (m.whole _ hw).1
  apply recent_iff.mpr
  intro j hj
  obtain ⟨u, hu, full⟩ := m.full _ hj
  have cover : key u = .chunk k (taskOf t 0) ∧ j < last u := by
    rcases full with named | ⟨a, b, l, r, n, rfl, same, lt, span⟩
    · exact ⟨(in_range named).1, (in_range named).2.1⟩
    · obtain ⟨rfl, task⟩ := Atom.chunk.inj same
      obtain ⟨rfl, rfl⟩ := taskOf_inj task
      exact ⟨rfl, by simp only [last]; omega⟩
  have eq := List.inj_on_of_nodup_map m.keys hu hw (cover.1.trans kw.symm)
  have lt := cover.2
  rw [eq, last] at lt
  omega

/-- A merged vector keeps exactly the last window of each task and connection.
An unmerged receipt list has the same property when its specification already
fits in one window per key. -/
theorem retained_perm {c : Config} {v : List Wait} {A : List Atom} (hs : 1 ≤ c.slots)
    (h : Stands c v A) (complete : Merged c v A ∨ retained c A = A) :
    (v.flatMap atomsOf).Perm (retained c A) := by
  apply (List.perm_ext_iff_of_nodup h.once (List.nodup_dedup _)).mpr
  intro a
  constructor
  · intro hit
    rcases complete with m | e
    · refine List.mem_dedup.mpr (List.mem_filter.mpr ⟨h.sound _ hit, ?_⟩)
      cases a with
      | message => rfl
      | chunk k t =>
        cases t with
        | cts i => exact m.recent (t := .Cts) (k := k) (i := i) hit
        | data i => exact m.recent (t := .Data) (k := k) (i := i) hit
        | copy i => exact m.recent (t := .Copy) (k := k) (i := i) hit
    · change a ∈ retained c A
      rw [e]; exact h.sound _ hit
  · intro mem
    obtain ⟨hit, near⟩ := List.mem_filter.mp (List.mem_dedup.mp mem)
    cases a with
    | message i =>
      obtain ⟨w, hw, named | ⟨_, _, _, _, _, _, impossible, _⟩⟩ := h.full _ hit
      · exact List.mem_flatMap.2 ⟨w, hw, named⟩
      · cases impossible
    | chunk k t =>
      cases t with
      | cts i => exact h.newest hs .Cts k i hit (recent_iff.mp near)
      | data i => exact h.newest hs .Data k i hit (recent_iff.mp near)
      | copy i => exact h.newest hs .Copy k i hit (recent_iff.mp near)

end RendezvousProof
