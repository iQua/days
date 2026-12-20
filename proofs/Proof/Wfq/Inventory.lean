import Proof.Wfq.Spec
import Aeneas
import Mathlib.Data.List.InsertIdx

/-! Stable ordering and inventory across events, including imported
ties and the temporary absence of a served packet from the deque. -/
namespace WfqProof

open WfqSpec LeanGuard.Days.Semantics

/-- No conclusion about a particular history before an imported cut is
needed. Its physical order breaks ties. -/
structure Disciplined (p : Port) : Prop where
  live : Inventory p
  ordered : Ordered p.tags p.waiting

private theorem unchanged {t : Tags} {xs : List Nat} {id : Nat} (fresh : id ∉ xs)
    (tag : Option Rat) (h : Ordered t xs) : Ordered (put t id tag) xs := by
  refine List.Pairwise.imp_of_mem ?_ h
  intro a b ha hb le
  have ne : ∀ k ∈ xs, k ≠ id := fun k mem eq => fresh (eq ▸ mem)
  simpa only [put, ne a ha, ne b hb, ite_false] using le

private theorem ordered_insert {t : Tags} {xs : List Nat} {id : Nat}
    (h : Ordered t xs) (fresh : id ∉ xs) (f : Rat) :
    Ordered (put t id (some f)) (xs.insertIdx (rank t xs f) id) := by
  induction xs with
  | nil => simp [Ordered, rank]
  | cons a xs ih =>
    have ⟨prior, tail⟩ := List.pairwise_cons.mp h
    have original := fresh
    simp only [List.mem_cons, not_or] at fresh
    obtain ⟨diff, absent⟩ := fresh
    have different : a ≠ id := Ne.symm diff
    have ne : ∀ k ∈ xs, k ≠ id := fun k mem eq => absent (eq ▸ mem)
    rw [rank, List.findIdx_cons]
    by_cases earlier : f < (t a).getD 0
    · simp only [decide_eq_true earlier, ite_true, List.insertIdx_zero]
      refine List.pairwise_cons.mpr ⟨?_, unchanged original _ h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · simpa [put, different] using earlier.le
      · simpa [put, ne b mem] using earlier.le.trans (prior b mem)
    · simp only [decide_eq_false earlier, Bool.false_eq_true, ite_false, List.insertIdx_succ_cons]
      refine List.pairwise_cons.mpr ⟨?_, ih tail absent⟩
      intro b hb
      rcases List.eq_or_mem_of_mem_insertIdx hb with rfl | mem
      · simpa [put, different] using le_of_not_gt earlier
      · simpa [put, different, ne b mem] using prior b mem

theorem Disciplined.enqueued {p p' : Port} {rate now : Nat} {x : Packet} {start f : Rat}
    (h : Disciplined p) (fresh : p.tags x.id = none)
    (step : enqueue p rate now x = .ok (p', start, f)) : Disciplined p' := by
  have missing : x.id ∉ p.waiting ++ p.serving.toList := by
    intro mem
    have present := (h.live.2 _).mpr mem
    simp [fresh] at present
  have no : x.id ∉ p.waiting := fun mem => missing (List.mem_append_left _ mem)
  unfold enqueue at step
  cases result : Wfq.enqueue 0 rate p.weights p.clock (packetClass x p.weights.length)
      x.sizeBytes now with
  | error reason => simp [result, Bind.bind, Except.bind] at step
  | ok out =>
    obtain ⟨clock, a, b⟩ := out
    simp only [result, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at step
    obtain ⟨rfl, rfl, rfl⟩ := step
    refine ⟨⟨?_, ?_⟩, ordered_insert h.ordered no b⟩
    · have perm := (List.perm_insertIdx x.id p.waiting
        (show rank p.tags p.waiting b ≤ p.waiting.length from List.findIdx_le_length)).append_right
        p.serving.toList
      exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨missing, h.live.1⟩)
    · intro k
      have le : rank p.tags p.waiting b ≤ p.waiting.length := List.findIdx_le_length
      by_cases eq : k = x.id
      · simp [put, eq, List.mem_insertIdx le]
      · simpa only [put, eq, ite_false, List.mem_append, List.mem_insertIdx le,
          false_or] using h.live.2 k

private def contender (t : Tags) (x : Nat × Nat) : Wfq.Waiting :=
  ⟨x.1, (t x.1).getD 0, x.2⟩

private def better (a b : Wfq.Waiting) : Wfq.Waiting :=
  if b.finish < a.finish || (b.finish = a.finish && b.order < a.order) then b else a

private theorem stays (t : Tags) (a : Nat) (xs : List Nat) (i : Nat)
    (least : ∀ b ∈ xs, (t a).getD 0 ≤ (t b).getD 0) :
    ((xs.zipIdx i).map (contender t)).foldl better (contender t (a,0)) = contender t (a,0) := by
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih =>
    have cmp : better (contender t (a,0)) (contender t (b,i)) = contender t (a,0) := by
      simp [better, contender, not_lt.mpr (least b List.mem_cons_self)]
    rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, cmp]
    exact ih _ fun x mem => least x (List.mem_cons_of_mem _ mem)

/-- Filtering an ordered physical queue preserves both order and ties.
The resulting head is LeanGuard's least finish at the earliest ordinal. -/
theorem eligible_head {t : Tags} {xs : List Nat} (order : Ordered t xs) (eligible : Nat → Bool) :
    winner t (xs.filter eligible) = (xs.filter eligible).head? := by
  have sorted := List.Pairwise.filter eligible order
  cases eq : xs.filter eligible with
  | nil => rfl
  | cons a ys =>
    rw [eq] at sorted
    have least := (List.pairwise_cons.mp sorted).1
    simp only [winner, List.zipIdx_cons, List.map_cons, Wfq.least]
    change (some (((ys.zipIdx 1).map (contender t)).foldl better
      (contender t (a,0)))).map Wfq.Waiting.payload = some a
    rw [stays t a ys 1 least]
    rfl

theorem Disciplined.select {p : Port} (h : Disciplined p) (free : p.serving = none)
    (eligible : Nat → Bool) : Disciplined (WfqSpec.select p eligible) := by
  rw [WfqSpec.select, eligible_head h.ordered]
  cases eq : (p.waiting.filter eligible).head? with
  | none => exact h
  | some id =>
    have mem := (List.mem_filter.mp (List.mem_of_mem_head? eq)).1
    have perm : (p.waiting.erase id ++ [id]).Perm (p.waiting ++ p.serving.toList) := by
      rw [free, Option.toList_none, List.append_nil]
      exact List.perm_append_comm.trans (List.perm_cons_erase mem).symm
    exact ⟨⟨perm.nodup_iff.mpr h.live.1, fun k => (h.live.2 k).trans perm.mem_iff.symm⟩,
      List.Pairwise.erase id h.ordered⟩

theorem Disciplined.complete {p p' : Port} {rate now : Nat} {x : Packet}
    (h : Disciplined p) (busy : p.serving = some x.id)
    (step : WfqSpec.complete p rate now x = .ok p') : Disciplined p' := by
  have nodup := h.live.1
  rw [busy, Option.toList_some] at nodup
  have nd := List.nodup_cons.mp (List.perm_append_comm.nodup_iff.mp nodup)
  change x.id ∉ p.waiting ∧ p.waiting.Nodup at nd
  unfold WfqSpec.complete at step
  cases result : Wfq.complete 0 rate p.weights p.clock (packetClass x p.weights.length) now with
  | error reason => simp [busy, result, Bind.bind, Except.bind] at step
  | ok clock =>
    simp [busy, result, Bind.bind, Except.bind, Pure.pure, Except.pure] at step
    subst p'
    refine ⟨⟨by simpa using nd.2, ?_⟩, unchanged nd.1 _ h.ordered⟩
    intro k
    by_cases eq : k = x.id
    · simp [put, eq, nd.1]
    · simpa [put, eq, busy] using h.live.2 k

end WfqProof
