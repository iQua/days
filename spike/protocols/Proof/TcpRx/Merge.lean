import Proof.TcpRx.Intervals

namespace TcpRxProof

open Aeneas Aeneas.Std Result Protocols
open RustTcpRx.image RustTcpRx.scalar


/-- The last_mut update either extends the last run or appends across a gap. -/
private inductive AddLast : List Span → Span → List Span → Prop where
  | first (x) : AddLast [] x [x]
  | append (xs : List Span) (y x : Span) (h : y.2 < x.1) :
      AddLast (xs ++ [y]) x ((xs ++ [y]) ++ [x])
  | extend (xs : List Span) (y x : Span) (h : x.1 ≤ y.2) :
      AddLast (xs ++ [y]) x (xs ++ [(y.1, max y.2 x.2)])

private theorem runs_snoc {n : Nat} {xs : List Span} {x : Span} :
    Runs n (xs ++ [x]) ↔ Runs n xs ∧ (n ≤ x.1 ∧ x.1 < x.2) ∧ (∀ z ∈ xs, z.2 < x.1) := by
  simp [Runs, List.pairwise_append]
  grind

private theorem covers_snoc {xs : List Span} {x : Span} {b : Nat} :
    Covers (xs ++ [x]) b ↔ Covers xs b ∨ (x.1 ≤ b ∧ b < x.2) := by
  simp [Covers]

private theorem add_last_spec {n : Nat} {xs ys : List Span} {x : Span}
    (step : AddLast xs x ys) (hm : Runs n xs) (hx : n ≤ x.1 ∧ x.1 < x.2)
    (ho : ∀ z ∈ xs, z.1 ≤ x.1) :
    Runs n ys ∧ ys.length ≤ xs.length + 1 ∧ (∀ z ∈ ys, z.1 ≤ x.1) ∧
    ∀ b, Covers ys b ↔ Covers xs b ∨ (x.1 ≤ b ∧ b < x.2) := by
  cases step with
  | first x => simp [Runs, Covers, hx]
  | append xs y x hg =>
    obtain ⟨_, _, hgap⟩ := runs_snoc.mp hm
    refine ⟨runs_snoc.mpr ⟨hm, hx, ?_⟩, by simp, ?_, fun _ => covers_snoc⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · have := hgap z hz
        have := (runs_snoc.mp hm).2.1
        omega
      · simpa [List.mem_singleton.mp hz] using hg
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ho z hz
      · rw [List.mem_singleton.mp hz]
  | extend xs y x hg =>
    obtain ⟨hp, hy, hgap⟩ := runs_snoc.mp hm
    have hle := ho y (by simp)
    refine ⟨runs_snoc.mpr ⟨hp, ⟨hy.1, ?_⟩, hgap⟩, by simp, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le hy.2 (Nat.le_max_left _ _)
    · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
      exact ⟨fun z hz => ho z (by simp [hz]), hle⟩
    · intro b
      by_cases hc : Covers xs b
      · simp only [covers_snoc, hc, true_or]
      · simp only [covers_snoc, hc, false_or]
        omega

theorem next_cons {it : Buffer} {x : TcpReceiveRange} {xs : List TcpReceiveRange}
    (he : it.val = x :: xs) :
    ∃ rest, alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, rest) ∧ rest.val = xs := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · grind
  · next hn hd tl =>
    rw [tl] at he
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact ⟨_, rfl, alloc.vec.Vec.from_val _ _⟩

theorem next_nil {it : Buffer} (he : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it =
      @ok (Option TcpReceiveRange × alloc.vec.into_iter.IntoIter TcpReceiveRange) (none, it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · grind

private theorem advance {it : Buffer} {x : TcpReceiveRange} {xs : List TcpReceiveRange}
    (he : it.val = x :: xs) (m : Buffer) (hs : m.val.length < Usize.max) :
    ∃ rest m' : Buffer, rest.val = xs ∧
      tcp_receive_range_loop0 it m = tcp_receive_range_loop0 rest m' ∧
      AddLast (m.val.map span) (span x) (m'.val.map span) := by
  obtain ⟨rest, en, hv⟩ := next_cons he
  rw [tcp_receive_range_loop0.eq_1 it m]
  simp only [RustTcpRx.alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next, en,
    bind_ok, alloc.vec.Vec.deref_mut, lift, RustTcpRx.core.slice.Slice.last_mut]
  rcases List.eq_nil_or_concat' m.val with h | ⟨pre, last, h⟩
  · obtain ⟨m', ep, vm⟩ := success (alloc.vec.Vec.push_spec m x hs)
    refine ⟨rest, m', hv, ?_, ?_⟩
    · change m.slice.val = [] at h
      simp [h, ep]
    · rw [vm, h]
      exact .first _
  · change m.slice.val = pre ++ [last] at h
    simp [h, List.getLast?_append]
    refine ⟨rest, hv, ?_⟩
    by_cases hle : x.start.val ≤ last.end.val
    · simp only [hle, ite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [alloc.vec.Vec.val, Slice.from_val, h, List.map_append, List.map_singleton, span,
        core.cmp.impls.OrdU64.max_val]
      exact .extend _ _ _ hle
    · have hm : ∀ h1, (⟨Slice.from (pre ++ [last]) h1⟩ : Buffer) = m := by
        intro h1
        apply alloc.vec.Vec.ext
        simp only [alloc.vec.Vec.val, Slice.from_val, h]
      simp only [hle, ite_false, hm]
      obtain ⟨m', ep, vm⟩ := success (alloc.vec.Vec.push_spec m x hs)
      refine ⟨m', ?_, ?_⟩
      · simp [ep]
      · rw [vm]
        simp only [alloc.vec.Vec.val, h, List.map_append, List.map_singleton]
        exact .append _ _ _ (Nat.lt_of_not_ge hle)

/-- Draining a sorted buffer coalesces all overlapping and adjacent spans
    without losing or inventing any received bytes. -/
theorem merge_spec (n : Nat) (it m : Buffer)
    (hm : Runs n (m.val.map span))
    (hi : ∀ x ∈ it.val, n ≤ x.start.val ∧ x.start.val < x.end.val)
    (hs : it.val.Pairwise lex)
    (hb : ∀ x ∈ it.val, ∀ z ∈ m.val.map span, z.1 ≤ x.start.val)
    (hlen : it.val.length + m.val.length ≤ Usize.max) :
    ∃ out, tcp_receive_range_loop0 it m = ok out ∧ Runs n (out.val.map span) ∧
      ∀ b, Covers (out.val.map span) b ↔ Covers (m.val.map span ++ it.val.map span) b := by
  generalize he : it.val = xs at *
  induction xs generalizing it m with
  | nil =>
    refine ⟨m, ?_, hm, by simp⟩
    rw [tcp_receive_range_loop0.eq_1 it m]
    simp only [RustTcpRx.alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next,
      next_nil he, bind_ok]
    rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    obtain ⟨rest, m', er, eloop, step⟩ := advance he m (by omega)
    obtain ⟨hx, hi⟩ := List.forall_mem_cons.mp hi
    obtain ⟨hlex, hs⟩ := List.pairwise_cons.mp hs
    have hx' : n ≤ (span x).1 ∧ (span x).1 < (span x).2 := hx
    obtain ⟨hm', hsize, hb', hc⟩ := add_last_spec step hm hx' (hb x (by simp))
    simp only [List.length_map] at hsize
    have hnext : ∀ y ∈ xs, ∀ z ∈ m'.val.map span, z.1 ≤ y.start.val := by
      intro y hy z hz
      have hxy := hlex y hy
      unfold lex at hxy
      have : z.1 ≤ x.start.val := hb' z hz
      omega
    obtain ⟨out, eo, hr, hv⟩ := ih rest m' hm' er hi hs hnext (by omega)
    refine ⟨out, eloop.trans eo, hr, ?_⟩
    intro b
    rw [hv, covers_append, hc, covers_append, List.map_cons, covers_cons, or_assoc]

end TcpRxProof
