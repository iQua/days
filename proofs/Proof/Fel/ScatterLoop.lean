import Proof.Fel.Scatter

/-! # Induction over the unconsumed suffix of the *mutating* source vector -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark)

theorem scatter_loop (k : Usize) (t : U64) (todo : List Raw) (s : Scan H M) (read : Usize)
    (rest : s.src.val.drop read.val = todo)
    (bounds : s.pos.val ≤ read.val) (readable : read.val ≤ s.src.val.length)
    (space : s.now.val.length + todo.length ≤ Usize.max)
    (room : ∀ i, (s.bin m k i).length + todo.length ≤ Usize.max)
    (valid : ∀ a ∈ todo, kind a.kind ≠ .retransmissionTimeout ∧ t.val ≤ a.key.time_ns.val) :
    ∃ out : Scan H M,
      fel.RadixFutureEvents.scatter_bucket_loop c.heap c.map s.r s.now s.src t k s.pos read =
        ok out.result ∧ Scattered m k t s out (todo.map (project m)) ∧
      out.pos.val ≤ out.src.val.length := by
  induction todo generalizing s read with
  | nil =>
    have done : ¬ read < alloc.vec.Vec.len s.src := by
      have := congrArg List.length rest
      simp only [List.length_drop, List.length_nil] at this
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      omega
    refine ⟨s, ?_, ⟨by simp, by simp, rfl, rfl, rfl⟩, bounds.trans readable⟩
    rw [fel.RadixFutureEvents.scatter_bucket_loop.eq_1]
    simp [done, Scan.result]
  | cons a todo ih =>
    have available : read.val < s.src.val.length := by
      have := congrArg List.length rest
      simp only [List.length_drop, List.length_cons] at this
      omega
    have guard : read < alloc.vec.Vec.len s.src := by
      simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] using available
    rw [List.drop_eq_getElem_cons available] at rest
    obtain ⟨head, tail⟩ := List.cons.inj rest
    obtain ⟨_, get, rfl⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec s.src read available)
    have cap := s.src.property
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := read) (y := 1#usize) (by simp; omega))
    have inc : next.val = read.val + 1 := by simpa using val
    simp only [List.length_cons] at space room
    obtain ⟨plain, low⟩ := valid a List.mem_cons_self
    obtain ⟨mid, call, moved, behind, len, untouched⟩ :=
      scatter_item c m s t k a plain low (bounds.trans_lt available)
        (by omega) (fun i => by have := room i; omega)
    have more : mid.src.val.drop next.val = todo := by
      rw [inc, untouched _ (by omega), tail]
    have capacity : mid.now.val.length + todo.length ≤ Usize.max := by
      have size := congrArg List.length moved.now
      have := List.length_filter_le (atTime t.val) [project m a]
      simp only [List.length_map, List.length_append, List.length_singleton] at size this
      omega
    have bins (i : Nat) : (mid.bin m k i).length + todo.length ≤ Usize.max := by
      have size := congrArg List.length (moved.bins i)
      have := List.length_filter_le (keepAt t.val i) [project m a]
      simp only [List.length_append, List.length_singleton] at size this
      have := room i
      omega
    obtain ⟨out, result, effects, endPos⟩ := ih mid next more (by omega) (by omega) capacity bins
      (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    refine ⟨out, ?_, moved.cons effects, endPos⟩
    rw [fel.RadixFutureEvents.scatter_bucket_loop.eq_1]
    simp only [ite_eq_left guard, alloc.vec.Vec.index_slice_index, get, bind_ok, head, call,
      Scan.result, step]
    exact result

end FelProof.Live
