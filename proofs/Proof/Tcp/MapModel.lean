import Proof.Tcp.Ledger

/-! A sorted association list keyed by 64-bit sequence numbers satisfies `Ledger.MapContract`, so
the ledger theorems' map premise is satisfiable (it is what `BTreeMap<u64, PacketDescriptor>`
provides in the trusted base). `CheckStream.lean` replays the real-run witness through this
model. -/

namespace TcpProof.MapModel

open Aeneas Aeneas.Std Result RustTime TcpStream TcpProof.Ledger

/-- Entries in strictly increasing key order. -/
def Sorted (l : List (U64 × D)) : Prop := l.Pairwise (fun a b => a.1.val < b.1.val)

abbrev Model := { l : List (U64 × D) // Sorted l }

def view (m : Model) : List (ℕ × D) := m.1.map fun e => (e.1.val, e.2)

/-- Store `d` under `k`, replacing an entry with the same key and keeping key order. -/
def insertKey (k : U64) (d : D) : List (U64 × D) → List (U64 × D)
  | [] => [(k, d)]
  | (t, e) :: q =>
      if k.val < t.val then (k, d) :: (t, e) :: q
      else if k.val = t.val then (k, d) :: q
      else (t, e) :: insertKey k d q

theorem insertKey_view (k : U64) (d : D) (l : List (U64 × D)) :
    (insertKey k d l).map (fun e => (e.1.val, e.2)) =
      TcpStream.record k.val d (l.map fun e => (e.1.val, e.2)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨t, e⟩ := x
    simp only [insertKey, List.map_cons, TcpStream.record]
    split_ifs <;> simp [ih]

theorem insertKey_mem {k : U64} {d : D} {l : List (U64 × D)} {x : U64 × D}
    (h : x ∈ insertKey k d l) : x = (k, d) ∨ x ∈ l := by
  induction l with
  | nil => simp [insertKey] at h; exact Or.inl h
  | cons y l ih =>
    obtain ⟨t, e⟩ := y
    simp only [insertKey] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem insertKey_sorted (k : U64) (d : D) {l : List (U64 × D)} (s : Sorted l) :
    Sorted (insertKey k d l) := by
  induction l with
  | nil => simp [insertKey, Sorted]
  | cons x l ih =>
    obtain ⟨t, e⟩ := x
    unfold Sorted at s ⊢
    rw [List.pairwise_cons] at s
    simp only [insertKey]
    split_ifs with lt eq
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr s⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt
      · exact lt_trans lt (s.1 y hy)
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => by rw [eq]; exact s.1 y hy, s.2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih s.2⟩
      rcases insertKey_mem hy with rfl | hy
      · simp only; omega
      · exact s.1 y hy

def ops : tcp_ledger.Segments Model where
  is_empty m := ok m.1.isEmpty
  split_off m k :=
    ok (⟨m.1.filter (fun e => decide (k.val ≤ e.1.val)), List.Pairwise.filter _ m.2⟩,
        ⟨m.1.filter (fun e => decide (e.1.val < k.val)), List.Pairwise.filter _ m.2⟩)
  pop_last m := ok (m.1.getLast?, ⟨m.1.dropLast, List.Pairwise.sublist (List.dropLast_sublist _) m.2⟩)
  get m k := ok ((m.1.find? (fun e => decide (e.1.val = k.val))).map Prod.snd)
  insert m k d :=
    ok ((m.1.find? (fun e => decide (e.1.val = k.val))).map Prod.snd,
        ⟨insertKey k d m.1, insertKey_sorted k d m.2⟩)
  first_from m k := ok (m.1.find? (fun e => decide (k.val ≤ e.1.val)))

/-- The empty ledger of a flow. -/
def empty : Model := ⟨[], List.Pairwise.nil⟩

theorem word64_self (k : U64) : word64 k.val = k :=
  UScalar.eq_of_val_eq (word64_val (by have := k.hBounds; simpa using this))

theorem find_view (l : List (U64 × D)) (p : ℕ × D → Bool) :
    (l.map fun e => (e.1.val, e.2)).find? p =
      (l.find? fun e => p (e.1.val, e.2)).map fun e => (e.1.val, e.2) := by
  rw [List.find?_map]; rfl

/-- The sorted-list model meets the ordered-map contract the ledger proofs assume. -/
theorem contract : MapContract ops view where
  is_empty m := by simp [ops, view]
  sorted m := by
    unfold view; rw [List.pairwise_map]; exact m.2
  fits m e he := by
    unfold view at he
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
    have := x.1.hBounds; simpa using this
  split_off m k := ⟨_, _, rfl, by simp [view, List.filter_map, Function.comp_def],
    by simp [view, List.filter_map, Function.comp_def]⟩
  pop_none m h := by
    have z : m.1 = [] := by simpa [view] using h
    exact ⟨⟨m.1.dropLast, List.Pairwise.sublist (List.dropLast_sublist _) m.2⟩,
      by simp [ops, z], by simp [view, z]⟩
  pop_some m init e h := by
    have ne : m.1 ≠ [] := by intro z; simp [view, z] at h
    have split := (List.dropLast_append_getLast ne).symm
    have h' := h
    rw [view, split, List.map_append, List.map_singleton] at h'
    obtain ⟨hi, he⟩ := List.append_inj' h' rfl
    simp only [List.cons.injEq, and_true] at he
    refine ⟨⟨m.1.dropLast, List.Pairwise.sublist (List.dropLast_sublist _) m.2⟩, ?_,
      by simpa [view] using hi⟩
    simp only [ops, List.getLast?_eq_getLast ne, ← he, word64_self]
  get m k := by
    simp only [ops, view, find_view, Option.map_map]; rfl
  insert m k d := ⟨⟨insertKey k d m.1, insertKey_sorted k d m.2⟩,
    by simp only [ops, view, find_view, Option.map_map]; rfl, insertKey_view k d m.1⟩
  first_from m k := ⟨_, rfl, by simp only [view, find_view]⟩

end TcpProof.MapModel
