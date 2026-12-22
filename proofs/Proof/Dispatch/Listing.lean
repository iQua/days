import Proof.Dispatch.Trace

/-! # The packets that a result lists

The model lists the packets of a cut in the order of their ids. It takes the first descriptor of
each id and joins the CE bits. `listed` says which descriptors that are. -/

namespace DispatchProof.Listing

open DaysExecutor Trace

/-- The first descriptor of the list with the id `k`. -/
def named (l : List PacketDescriptor) (k : Nat) : Option PacketDescriptor := l.find? fun d => d.id = k

theorem named_append (l m : List PacketDescriptor) (k : Nat) : named (l ++ m) k = (named l k).or (named m k) :=
  List.find?_append ..

/-- Two lists in the order of the ids with the same descriptors are equal. -/
theorem sorted_ext {l m : List PacketDescriptor} (sl : Sorted l) (sm : Sorted m) (same : ∀ d, d ∈ l ↔ d ∈ m) : l = m := by
  have once : ∀ {xs : List PacketDescriptor}, Sorted xs → xs.Nodup := fun s => s.imp fun lt eq => by subst eq; exact Nat.lt_irrefl _ lt
  exact List.Perm.eq_of_pairwise (fun a b _ _ ab ba => absurd ab (Nat.lt_asymm ba)) sl sm ((List.perm_ext_iff_of_nodup (once sl) (once sm)).mpr same)

private theorem installed {xs : List PacketDescriptor} (sorted : Sorted xs) (p d : PacketDescriptor) :
    d ∈ installDescriptor p xs ↔ (d.id ≠ p.id ∧ d ∈ xs) ∨ (d.id = p.id ∧
      ((∃ h ∈ xs, h.id = p.id ∧ d = { h with ecnMarked := h.ecnMarked || p.ecnMarked }) ∨ ((∀ h ∈ xs, h.id ≠ p.id) ∧ d = p))) := by
  induction xs with
  | nil =>
    simp only [installDescriptor, List.mem_singleton, List.not_mem_nil, and_false, false_or, false_and, exists_false]
    exact ⟨fun h => ⟨congrArg _ h, fun _ no => no.elim, h⟩, fun h => h.2.2⟩
  | cons x xs ih =>
    obtain ⟨all, good⟩ := List.pairwise_cons.mp sorted
    rw [installDescriptor]
    split
    · rename_i eq
      have later : ∀ h ∈ xs, h.id ≠ p.id := fun h mem same => Nat.ne_of_gt (all h mem) (same.trans eq)
      constructor
      · intro mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr ⟨eq.symm, .inl ⟨x, List.mem_cons_self, eq.symm, rfl⟩⟩
        · exact .inl ⟨later d mem, List.mem_cons_of_mem _ mem⟩
      · rintro (⟨ne, mem⟩ | ⟨_, ⟨h, mem, id, rfl⟩ | ⟨none', _⟩⟩)
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact absurd eq.symm ne
          · exact List.mem_cons_of_mem _ mem
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact List.mem_cons_self
          · exact absurd id (later h mem)
        · exact absurd eq.symm (none' x List.mem_cons_self)
    · rename_i ne
      split
      · rename_i le
        have lt : p.id < x.id := Nat.lt_of_le_of_ne le ne
        have later : ∀ h ∈ x :: xs, h.id ≠ p.id := fun h mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact Nat.ne_of_gt lt
          · exact Nat.ne_of_gt (Nat.lt_trans lt (all h mem))
        constructor
        · intro mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact .inr ⟨rfl, .inr ⟨later, rfl⟩⟩
          · exact .inl ⟨later d mem, mem⟩
        · rintro (⟨_, mem⟩ | ⟨_, ⟨h, mem, id, _⟩ | ⟨_, rfl⟩⟩)
          · exact List.mem_cons_of_mem _ mem
          · exact absurd id (later h mem)
          · exact List.mem_cons_self
      · rw [List.mem_cons, ih good]
        constructor
        · rintro (rfl | ⟨ne', mem⟩ | ⟨id, ⟨h, mem, id', eq⟩ | ⟨none', eq⟩⟩)
          · exact .inl ⟨fun h => ne h.symm, List.mem_cons_self⟩
          · exact .inl ⟨ne', List.mem_cons_of_mem _ mem⟩
          · exact .inr ⟨id, .inl ⟨h, List.mem_cons_of_mem _ mem, id', eq⟩⟩
          · exact .inr ⟨id, .inr ⟨List.forall_mem_cons.mpr ⟨fun h => ne h.symm, none'⟩, eq⟩⟩
        · rintro (⟨ne', mem⟩ | ⟨id, ⟨h, mem, id', eq⟩ | ⟨none', eq⟩⟩)
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact .inl rfl
            · exact .inr (.inl ⟨ne', mem⟩)
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact absurd id'.symm ne
            · exact .inr (.inr ⟨id, .inl ⟨h, mem, id', eq⟩⟩)
          · exact .inr (.inr ⟨id, .inr ⟨fun h mem => none' h (List.mem_cons_of_mem _ mem), eq⟩⟩)

/-- The descriptor that the model lists for the id of `d`. -/
def first (l : List PacketDescriptor) (k : Nat) : Option PacketDescriptor :=
  (named l k).map fun f => { f with ecnMarked := l.any fun g => g.id == k && g.ecnMarked }

private theorem folded (l : List PacketDescriptor) :
    Sorted (canonicalizeDescriptors l) ∧ ∀ d, d ∈ canonicalizeDescriptors l ↔ first l d.id = some d := by
  unfold canonicalizeDescriptors
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, fun d => by simp [first, named]⟩
  | append_singleton l p ih =>
    obtain ⟨sorted, all⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨ordered sorted p, fun d => ?_⟩
    rw [installed sorted]
    by_cases is : d.id = p.id
    · have last : named [p] d.id = some p := by simp [named, is]
      cases old : named l d.id with
      | none =>
        have away : ∀ h ∈ l, h.id ≠ d.id := by simpa [named, List.find?_eq_none] using old
        have none' : ∀ h ∈ l.foldl (fun current descriptor => installDescriptor descriptor current) [], h.id ≠ p.id := by
          intro h mem same
          have := (all h).mp mem
          rw [same, ← is] at this
          simp [first, old] at this
        have bits : (l.any fun g => g.id == d.id && g.ecnMarked) = false := by
          rw [List.any_eq_false]; intro h mem; simp [away h mem]
        have value : first (l ++ [p]) d.id = some p := by
          unfold first
          rw [named_append, old, last, List.any_append, bits]
          simp [is]
        rw [value]
        constructor
        · rintro (⟨ne, _⟩ | ⟨_, ⟨h, mem, id, _⟩ | ⟨_, rfl⟩⟩)
          · exact absurd is ne
          · exact absurd id (none' h mem)
          · rfl
        · intro eq
          exact .inr ⟨is, .inr ⟨none', (Option.some.inj eq).symm⟩⟩
      | some f =>
        have idF : f.id = d.id := by simpa [named] using List.find?_some old
        let h : PacketDescriptor := { f with ecnMarked := l.any fun g => g.id == d.id && g.ecnMarked }
        have there : h ∈ l.foldl (fun current descriptor => installDescriptor descriptor current) [] := by
          rw [all]
          change first l f.id = _
          rw [idF]; simp [first, old, h]
        have value : first (l ++ [p]) d.id = some { h with ecnMarked := h.ecnMarked || p.ecnMarked } := by
          unfold first
          rw [named_append, old, List.any_append]
          simp [is, h]
        rw [value]
        constructor
        · rintro (⟨ne, _⟩ | ⟨_, ⟨g, mem, id, rfl⟩ | ⟨none', _⟩⟩)
          · exact absurd is ne
          · have := (all g).mp mem
            rw [id, ← is] at this
            simp only [first, old, Option.map_some, Option.some.injEq] at this
            rw [← this]
          · exact absurd (idF.trans is) (none' h there)
        · intro eq
          exact .inr ⟨is, .inl ⟨h, there, idF.trans is, (Option.some.inj eq).symm⟩⟩
    · have value : first (l ++ [p]) d.id = first l d.id := by
        have ne : ¬p.id = d.id := fun h => is h.symm
        have none' : named [p] d.id = none := by simp [named, ne]
        unfold first
        rw [named_append, none', Option.or_none, List.any_append]
        have other : (p.id == d.id) = false := beq_eq_false_iff_ne.mpr ne
        simp only [List.any_cons, List.any_nil, other, Bool.false_and, Bool.or_false]
      rw [value, ← all d]
      exact ⟨fun h => h.elim And.right fun h => absurd h.1 is, fun mem => .inl ⟨is, mem⟩⟩

theorem canonical_sorted (l : List PacketDescriptor) : Sorted (canonicalizeDescriptors l) := (folded l).1

/-- **The list has one descriptor for each id**: the first one of the input, with the CE bit if any has it. -/
theorem mem_canonical (l : List PacketDescriptor) (d : PacketDescriptor) : d ∈ canonicalizeDescriptors l ↔ first l d.id = some d :=
  (folded l).2 d

end DispatchProof.Listing
