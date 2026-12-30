import Proof.Rendezvous.Facts
import Proof.Endpoints.Funs

/-! The waits of one stage: what a list of waits stands for, and that `add` keeps it. -/

namespace RendezvousProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints RendezvousSpec
open scenario.compile.rendezvous (Wait)

abbrev RTask := scenario.compile.rendezvous.Task
abbrev RConfig := scenario.compile.rendezvous.Config
abbrev Refused := scenario.compile.rendezvous.Refusal
abbrev Answer := core.result.Result

def taskOf : RTask → Nat → Task
  | .Cts, i => .cts i
  | .Data, i => .data i
  | .Copy, i => .copy i

def configOf (c : RConfig) : Config :=
  ⟨c.slots.val, c.chunk_bytes.val, c.cts_bytes.val, c.cts_priority.map (·.val), c.consume_ns.val⟩

/-- The stages that a wait names. -/
def atomsOf : Wait → List Atom
  | .Message i => [.message i.val]
  | .Chunks t k first last =>
      (List.range' first.val (last.val - first.val)).map fun i => .chunk k.val (taskOf t i)

/-- How many of the last chunks stand for all chunks before them. -/
def width (c : Config) : RTask → Nat
  | .Copy => 1
  | _ => c.slots

/-- A wait for the last `width` chunks before `last` also stands for the earlier ones. -/
def covers (c : Config) (w : Wait) (a : Atom) : Prop :=
  a ∈ atomsOf w ∨ ∃ t k first last i, w = .Chunks t k first last ∧ a = .chunk k.val (taskOf t i) ∧
    i < first.val ∧ first.val + width c t ≤ last.val

/-- The waits `v` stand for the stages `A`: they name only stages of `A`, none of them twice, and
every stage of `A` is named or covered. -/
structure Stands (c : Config) (v : List Wait) (A : List Atom) : Prop where
  once : (v.flatMap atomsOf).Nodup
  sound : ∀ a ∈ v.flatMap atomsOf, a ∈ A
  full : ∀ a ∈ A, ∃ w ∈ v, covers c w a

/-- The message, or the connection and its task. -/
def key : Wait → Atom
  | .Message i => .message i.val
  | .Chunks t k _ _ => .chunk k.val (taskOf t 0)

def last : Wait → Nat
  | .Message _ => 0
  | .Chunks _ _ _ e => e.val

/-- A wait as `through` makes it, for at least one chunk. -/
def Whole (c : Config) : Wait → Prop
  | .Message _ => True
  | .Chunks t _ first e => first.val = e.val - width c t ∧ 0 < e.val

/-- A list as `add` builds it. -/
structure Merged (c : Config) (v : List Wait) (A : List Atom) : Prop where
  keys : (v.map key).Nodup
  whole : ∀ w ∈ v, Whole c w
  sound : ∀ w ∈ v, ∀ a ∈ atomsOf w, a ∈ A
  full : ∀ a ∈ A, ∃ w ∈ v, covers c w a

theorem taskOf_inj {t u : RTask} {i j : Nat} (h : taskOf t i = taskOf u j) : t = u ∧ i = j := by
  cases t <;> cases u <;> simp_all [taskOf]

theorem u32_val {a b : U32} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem atoms_nodup (w : Wait) : (atomsOf w).Nodup := by
  cases w with
  | Message i => simp [atomsOf]
  | Chunks t k f e =>
    refine List.Nodup.map ?_ (List.nodup_range' (step := 1))
    intro i j h
    simp only [Atom.chunk.injEq] at h
    exact (taskOf_inj h.2).2

/-- Waits with different keys name different stages. -/
theorem key_of_shared {v w : Wait} {a : Atom} (hv : a ∈ atomsOf v) (hw : a ∈ atomsOf w) :
    key v = key w := by
  cases v <;> cases w <;> simp only [atomsOf, List.mem_singleton, List.mem_map] at hv hw
  · subst hv; simpa [key] using hw
  · obtain ⟨_, _, h⟩ := hw; subst hv; cases h
  · obtain ⟨_, _, h⟩ := hv; subst hw; cases h
  · obtain ⟨_, _, h⟩ := hv
    obtain ⟨_, _, g⟩ := hw
    subst h
    simp only [Atom.chunk.injEq] at g
    simp only [key, g.1, (taskOf_inj g.2).1]

theorem Merged.stands {c : Config} {v : List Wait} {A : List Atom} (h : Merged c v A) :
    Stands c v A := by
  refine ⟨?_, ?_, h.full⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun w _ => atoms_nodup w, ?_⟩
    have keys : v.Pairwise fun x y => key x ≠ key y := List.pairwise_map.1 h.keys
    exact keys.imp fun ne a hx hy => ne (key_of_shared hx hy)
  · intro a ha
    obtain ⟨w, hw, aw⟩ := List.mem_flatMap.1 ha
    exact h.sound w hw a aw

theorem Merged.congr {c : Config} {v : List Wait} {A B : List Atom} (h : Merged c v A)
    (e : ∀ a, a ∈ A ↔ a ∈ B) : Merged c v B :=
  ⟨h.keys, h.whole, fun w hw a ha => (e a).1 (h.sound w hw a ha),
    fun a ha => h.full a ((e a).2 ha)⟩

theorem Stands.congr {c : Config} {v : List Wait} {A B : List Atom} (h : Stands c v A)
    (e : ∀ a, a ∈ A ↔ a ∈ B) : Stands c v B :=
  ⟨h.once, fun a ha => (e a).1 (h.sound a ha), fun a ha => h.full a ((e a).2 ha)⟩

theorem Merged.nil (c : Config) : Merged c [] [] := ⟨by simp, by simp, by simp, by simp⟩

/-- `add` as a function on lists. -/
def merge (w : Wait) : List Wait → List Wait
  | [] => [w]
  | x :: l => if key x = key w then (if last x < last w then w else x) :: l else x :: merge w l

theorem merge_keys (w : Wait) : ∀ l : List Wait,
    (merge w l).map key = if key w ∈ l.map key then l.map key else l.map key ++ [key w]
  | [] => by simp [merge]
  | x :: l => by
    simp only [merge]
    by_cases e : key x = key w
    · simp only [e, ↓reduceIte, List.map_cons, List.mem_cons, true_or]
      split <;> simp [e]
    · have e' : key w ≠ key x := fun h => e h.symm
      simp only [e, ↓reduceIte, List.map_cons, merge_keys w l, List.mem_cons, e', false_or]
      split <;> simp

theorem merge_mem (w : Wait) : ∀ (l : List Wait), ∀ x ∈ merge w l, x ∈ l ∨ x = w
  | [], x, h => by simpa [merge] using h
  | y :: l, x, h => by
    simp only [merge] at h
    split at h
    · split at h <;> simp only [List.mem_cons] at h ⊢ <;> tauto
    · rcases List.mem_cons.1 h with h | h
      · exact .inl (by simp [h])
      · rcases merge_mem w l x h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

theorem merge_length (w : Wait) : ∀ l : List Wait, (merge w l).length ≤ l.length + 1
  | [] => by simp [merge]
  | x :: l => by
    have := merge_length w l
    simp only [merge]
    split <;> simp only [List.length_cons] <;> omega

/-- Of two waits with one key, that with the later end covers what the other one covers. -/
theorem covers_later {c : Config} {x w : Wait} (hx : Whole c x) (hw : Whole c w)
    (k : key x = key w) (le : last x ≤ last w) {a : Atom} (h : covers c x a) : covers c w a := by
  cases x with
  | Message i =>
    cases w with
    | Message j =>
      simp only [key, Atom.message.injEq] at k
      have : i = j := u32_val k
      exact this ▸ h
    | Chunks => simp [key] at k
  | Chunks t q f e =>
    cases w with
    | Message => simp [key] at k
    | Chunks u r g d =>
      simp only [key, Atom.chunk.injEq] at k
      have tu := (taskOf_inj k.2).1
      have qr := u32_val k.1
      subst tu qr
      simp only [Whole, last] at hx hw le
      have pick : ∀ i, i < e.val → a = .chunk q.val (taskOf t i) →
          covers c (.Chunks t q g d) a := by
        intro i lt ea
        by_cases low : i < g.val
        · exact .inr ⟨t, q, g, d, i, rfl, ea, low, by omega⟩
        · refine .inl ?_
          simp only [atomsOf, List.mem_map, List.mem_range'_1]
          exact ⟨i, by omega, ea.symm⟩
      rcases h with h | ⟨t', k', f', l', i, e1, e2, lt, _⟩
      · simp only [atomsOf, List.mem_map, List.mem_range'_1] at h
        obtain ⟨i, r, ea⟩ := h
        exact pick i (by omega) ea.symm
      · simp only [scenario.compile.rendezvous.Wait.Chunks.injEq] at e1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
        exact pick i (by omega) e2

/-- Whatever was covered stays covered, and so does what `w` covers. -/
theorem merge_covers {c : Config} {w : Wait} (hw : Whole c w) {a : Atom} :
    ∀ (l : List Wait), (∀ x ∈ l, Whole c x) → ((∃ x ∈ l, covers c x a) ∨ covers c w a) →
      ∃ x ∈ merge w l, covers c x a
  | [], _, h => by
    rcases h with ⟨x, hx, _⟩ | h
    · simp at hx
    · exact ⟨w, by simp [merge], h⟩
  | y :: l, hl, h => by
    have hy := hl y (by simp)
    simp only [merge]
    by_cases k : key y = key w
    · simp only [k, ↓reduceIte]
      have best : ∃ z, z = (if last y < last w then w else y) ∧
          ((covers c y a ∨ covers c w a) → covers c z a) := by
        refine ⟨_, rfl, ?_⟩
        split
        · rename_i lt
          rintro (h | h)
          · exact covers_later hy hw k (Nat.le_of_lt lt) h
          · exact h
        · rename_i ge
          rintro (h | h)
          · exact h
          · exact covers_later hw hy k.symm (by omega) h
      obtain ⟨z, ez, hz⟩ := best
      rw [← ez]
      rcases h with ⟨x, hx, cx⟩ | h
      · rcases List.mem_cons.1 hx with e | hx
        · exact ⟨z, by simp, hz (.inl (e ▸ cx))⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, cx⟩
      · exact ⟨z, by simp, hz (.inr h)⟩
    · simp only [k, ↓reduceIte]
      have ih := merge_covers hw (a := a) l fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rcases h with ⟨x, hx, cx⟩ | h
      · rcases List.mem_cons.1 hx with e | hx
        · exact ⟨y, by simp, e ▸ cx⟩
        · obtain ⟨z, hz, cz⟩ := ih (.inl ⟨x, hx, cx⟩)
          exact ⟨z, List.mem_cons_of_mem _ hz, cz⟩
      · obtain ⟨z, hz, cz⟩ := ih (.inr h)
        exact ⟨z, List.mem_cons_of_mem _ hz, cz⟩

theorem Merged.merge {c : Config} {v : List Wait} {A : List Atom} (h : Merged c v A) {w : Wait}
    (hw : Whole c w) : Merged c (merge w v) (A ++ atomsOf w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [merge_keys]
    split
    · exact h.keys
    · rename_i new
      rw [List.nodup_append]
      refine ⟨h.keys, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.mem_singleton] at hb
      exact new (hb ▸ e ▸ ha)
  · intro x hx
    rcases merge_mem w v x hx with hx | rfl
    · exact h.whole x hx
    · exact hw
  · intro x hx a ha
    rcases merge_mem w v x hx with hx | rfl
    · exact List.mem_append_left _ (h.sound x hx a ha)
    · exact List.mem_append_right _ ha
  · intro a ha
    refine merge_covers hw v h.whole ?_
    rcases List.mem_append.1 ha with ha | ha
    · exact .inl (h.full a ha)
    · exact .inr (.inl ha)

/-! ## The Rust functions -/

theorem same_refines (a b : Wait) :
    scenario.compile.rendezvous.same a b = ok (decide (key a = key b)) := by
  cases a with
  | Message i =>
    cases b with
    | Message j =>
      simp only [scenario.compile.rendezvous.same, key, Atom.message.injEq]
      congr 1
      exact decide_eq_decide.2 (UScalar.eq_equiv i j)
    | Chunks => simp [scenario.compile.rendezvous.same, key]
  | Chunks t k f e =>
    cases b with
    | Message => simp [scenario.compile.rendezvous.same, key]
    | Chunks u l g d =>
      have kl : (k = l) = (k.val = l.val) := propext (UScalar.eq_equiv k l)
      cases t <;> cases u <;>
        simp [scenario.compile.rendezvous.same, key, taskOf, lift, kl, read_discriminant] <;>
        exact fun h => absurd (congrArg (·.val) h) (by simp +decide [scenario.compile.rendezvous.Task.read_discriminant])

theorem end_refines (w : Wait) :
    ∃ e, scenario.compile.rendezvous.end w = ok e ∧ e.val = last w := by
  cases w with
  | Message i => exact ⟨0#u32, rfl, rfl⟩
  | Chunks t k f e => exact ⟨e, rfl, rfl⟩

theorem add_loop_refines (v : alloc.vec.Vec Wait) (w : Wait) (i : Usize)
    (hi : i.val ≤ v.val.length) (room : v.val.length < Usize.max) :
    ∃ r, scenario.compile.rendezvous.add_loop v w i = ok r ∧
      r.val = v.val.take i.val ++ merge w (v.val.drop i.val) := by
  rw [scenario.compile.rendezvous.add_loop.eq_def]
  by_cases lt : i.val < v.val.length
  · have lt' : i < alloc.vec.Vec.len v := by scalar_tac
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v i lt)
    have cut : v.val.drop i.val = x :: v.val.drop (i.val + 1) := by
      rw [xv]; exact List.drop_eq_getElem_cons lt
    obtain ⟨a, ha, av⟩ := end_refines x
    obtain ⟨b, hb, bv⟩ := end_refines w
    by_cases k : key x = key w
    · by_cases le : last x < last w
      · have le' : a < b := by scalar_tac
        obtain ⟨⟨p, back⟩, hp, -, eb⟩ := success (alloc.vec.Vec.index_mut_usize_spec v i lt)
        refine ⟨back w, ?_, ?_⟩
        · simp only [lt', ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, same_refines, k,
            decide_true, ha, hb, le', alloc.vec.Vec.index_mut_slice_index, hp]
          rfl
        · rw [eb, cut, merge]
          simp only [k, ↓reduceIte, le, alloc.vec.Vec.set_val_eq]
          rw [List.set_eq_take_append_cons_drop]
          simp [lt]
      · have le' : ¬ a < b := by scalar_tac
        refine ⟨v, ?_, ?_⟩
        · simp only [lt', ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, same_refines, k,
            decide_true, ha, hb, le']
        · rw [cut, merge]
          simp only [k, ↓reduceIte, le]
          rw [← cut, List.take_append_drop]
    · obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at jv
      have dec : v.val.length - j.val < v.val.length - i.val := by omega
      obtain ⟨r, hr, rv⟩ := add_loop_refines v w j (by omega) room
      refine ⟨r, ?_, ?_⟩
      · simp only [lt', ↓reduceIte, alloc.vec.Vec.index_slice_index, hx, bind_ok, same_refines, k,
          decide_false, Bool.false_eq_true, hj, hr]
      · rw [rv, cut, merge, jv, List.take_add_one, List.getElem?_eq_getElem lt, ← xv]
        simp [k]
  · have ge : ¬ i < alloc.vec.Vec.len v := by scalar_tac
    obtain ⟨r, hr, rv⟩ := success (alloc.vec.Vec.push_spec v w room)
    refine ⟨r, by simp only [ge, ↓reduceIte, hr], ?_⟩
    have e : i.val = v.val.length := by omega
    simp [rv, e, merge]
termination_by v.val.length - i.val
decreasing_by exact dec

/-- The waits of `add` for a wait that `through` makes. -/
def Fitting (c : Config) : Wait → Prop
  | .Message _ => True
  | .Chunks t _ first e => first.val = e.val - width c t

/-- `add` keeps the meaning of the list and adds that of `w`. -/
theorem add_refines (c : Config) (v : alloc.vec.Vec Wait) (w : Wait) (A : List Atom)
    (h : Merged c v.val A) (hw : Fitting c w) (room : v.val.length < Usize.max) :
    ∃ r, scenario.compile.rendezvous.add v w = ok r ∧ Merged c r.val (A ++ atomsOf w) ∧
      r.val.length ≤ v.val.length + 1 := by
  have go : Whole c w → ∃ r, scenario.compile.rendezvous.add_loop v w 0#usize = ok r ∧
      Merged c r.val (A ++ atomsOf w) ∧ r.val.length ≤ v.val.length + 1 := by
    intro hw
    obtain ⟨r, hr, rv⟩ := add_loop_refines v w 0#usize (by simp) room
    simp at rv
    exact ⟨r, hr, rv ▸ h.merge hw, rv ▸ merge_length w v.val⟩
  cases w with
  | Message i =>
    simp only [scenario.compile.rendezvous.add, scenario.compile.rendezvous.empty, bind_ok,
      Bool.false_eq_true, ↓reduceIte]
    exact go trivial
  | Chunks t k f e =>
    by_cases z : e = 0#u32
    · refine ⟨v, by simp [scenario.compile.rendezvous.add, scenario.compile.rendezvous.empty, z],
        ?_, by omega⟩
      simpa [atomsOf, z] using h
    · have pos : 0 < e.val := by
        have : e.val ≠ 0 := fun n => z (UScalar.eq_of_val_eq (by simpa using n))
        omega
      obtain ⟨r, hr, rest⟩ := go ⟨hw, pos⟩
      exact ⟨r, by simp [scenario.compile.rendezvous.add, scenario.compile.rendezvous.empty, z, hr],
        rest⟩

end RendezvousProof
