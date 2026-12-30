import Proof.Dispatch.Trace

/-! # The packets that a result lists

The model lists the packets of a cut in the order of their ids. It takes an intact descriptor
when available and joins the CE bits. `listed` says which descriptors that are. -/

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

/-- Retain the first intact observation when possible, or the first
header when those are the only observations. Combine every CE bit. -/
def first (l : List PacketDescriptor) (k : Nat) : Option PacketDescriptor :=
  l.foldl (fun old p => if k = p.id then some (retain p old) else old) none

theorem first_append (l : List PacketDescriptor) (p : PacketDescriptor) (k : Nat) :
    first (l ++ [p]) k = if k = p.id then some (retain p (first l k)) else first l k := by
  simp [first]

/-- Recover the original description on lists of intact descriptors. -/
theorem first_whole {l : List PacketDescriptor} (k : Nat) (plain : ∀ d ∈ l, d.kind ≠ .roceTrimmed) :
    first l k = (named l k).map fun f => { f with ecnMarked := l.any fun g => g.id == k && g.ecnMarked } := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    have prev := fun d (h : d ∈ l) => plain d (List.mem_append_left _ h)
    rw [first_append, ih prev, named_append, List.any_append]
    by_cases hit : k = p.id
    · subst k
      cases read : named l p.id with
      | none =>
        have away : ∀ d ∈ l, d.id ≠ p.id := by simpa [named, List.find?_eq_none] using read
        have clear : (l.any fun g => g.id == p.id && g.ecnMarked) = false := by
          rw [List.any_eq_false]
          intro d mem
          simp [away d mem]
        simp [named, retain, clear]
      | some q =>
        have intact := prev q (List.mem_of_find?_eq_some read)
        simp [retain, joinedObservation, intact]
    · have no : p.id ≠ k := Ne.symm hit
      have skip : named [p] k = none := by simp [named, no]
      simp [skip, hit, beq_eq_false_iff_ne.mpr no]

private theorem found_iff {l : List PacketDescriptor} (sorted : Sorted l) (d : PacketDescriptor) :
    d ∈ l ↔ Trace.lookup d.id l = some d := by
  induction l with
  | nil => simp [Trace.lookup]
  | cons a l ih =>
    obtain ⟨all, rest⟩ := List.pairwise_cons.mp sorted
    rw [List.mem_cons, Trace.lookup]
    by_cases hit : d.id = a.id
    · have out : d ∉ l := fun h => Nat.ne_of_lt (all d h) hit.symm
      simp [hit, out, eq_comm]
    · have ne : d ≠ a := fun h => hit (congrArg _ h)
      simp only [ite_eq_right hit, ne, false_or, ih rest]

private theorem folded (l : List PacketDescriptor) :
    Sorted (canonicalizeDescriptors l) ∧ ∀ k, Trace.lookup k (canonicalizeDescriptors l) = first l k := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨List.Pairwise.nil, fun _ => rfl⟩
  | append_singleton l p ih =>
    have put : canonicalizeDescriptors (l ++ [p]) = installDescriptor p (canonicalizeDescriptors l) := by
      simp [canonicalizeDescriptors]
    rw [put]
    refine ⟨ordered ih.1 p, fun k => ?_⟩
    rw [install ih.1, ih.2, first_append]

theorem canonical_sorted (l : List PacketDescriptor) : Sorted (canonicalizeDescriptors l) := (folded l).1

/-- The canonical list has exactly the retained descriptor of each id. -/
theorem mem_canonical (l : List PacketDescriptor) (d : PacketDescriptor) :
    d ∈ canonicalizeDescriptors l ↔ first l d.id = some d := by
  rw [found_iff (folded l).1, (folded l).2]

end DispatchProof.Listing
