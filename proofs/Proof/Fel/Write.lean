import Proof.Fel.Storage

/-! # The extracted vector append, timestamp comparison and mask update -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} {m : Mark} {r : Radix H M} {xs : Entries}

theorem minimum_at (r : Radix H M) (b : Usize) (h : b.val < r.bucket_min.val.length) :
    (cache r).minimum b.val = (r.bucket_min.val[b.val]'h).val := by
  simp only [cache, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

private theorem update_cache (r : Radix H M) (a : Raw) (m : Mark) (b : Usize)
    (h : b.val < r.bucket_min.val.length) (v : alloc.vec.Vec Raw)
    (bit : U64) (shift : bit.bv = 1#64 <<< b.val) :
    cache { r with
      buckets := r.buckets.set b v,
      non_empty := r.non_empty ||| bit,
      bucket_min := if a.key.time_ns < r.bucket_min.val[b.val] then
        r.bucket_min.set b a.key.time_ns else r.bucket_min } =
    (cache r).push b.val (project m a) := by
  have before := minimum_at r b h
  unfold cache Cache.push
  congr 1
  · change r.non_empty.bv ||| bit.bv = r.non_empty.bv ||| (1#64 <<< b.val)
    rw [shift]
  · funext i
    by_cases same : i = b.val
    · subst i
      split <;> simp_all only [Array.set_val_eq, List.getElem?_set_self,
        List.getElem?_eq_getElem h, Option.map_some, Option.getD_some, project_key, key,
        UScalar.lt_equiv, true_and, ↓reduceIte]
    · split <;> simp [Array.set_val_eq, List.getElem?_set_ne (Ne.symm same), same]

/-- The Rust append changes exactly one vector, in either minimum-cache branch. -/
theorem push_bucket (c : Store H M) (good : Placed m r xs) (a : Raw) (b : Usize)
    (index : b.val < 64) (room : xs.length < Usize.max) :
    ∃ out, fel.RadixFutureEvents.push_bucket c.heap c.map r b a = ok out ∧
      Placed m out ((b.val, project m a) :: xs) ∧ out.last_time_ns = r.last_time_ns ∧
      out.current = r.current ∧ out.timers = r.timers := by
  have bound : b.val < r.buckets.val.length := by simpa using index
  have atMin : b.val < r.bucket_min.val.length := by simpa using index
  obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
    (Array.index_mut_usize_spec r.buckets b (by simpa using index))
  obtain ⟨_, read, rfl⟩ := Protocols.success
    (Array.index_usize_spec r.bucket_min b (by simpa using index))
  have space : r.buckets.val[b.val].val.length < Usize.max := by
    have n := (good.bins b.val bound).length_eq
    simp only [List.length_map, bin] at n
    rw [n]
    exact (List.length_filter_le ..).trans_lt room
  obtain ⟨v, push, appended⟩ := Protocols.success (alloc.vec.Vec.push_spec _ a space)
  obtain ⟨_, update, rfl⟩ := Protocols.success
    (Array.update_spec r.bucket_min b a.key.time_ns (by simpa using index))
  obtain ⟨bit, shl, _, shift⟩ := Protocols.success (U64.ShiftLeft_spec (1#u64) b index)
  let out := { r with
    buckets := r.buckets.set b v, non_empty := r.non_empty ||| bit,
    bucket_min := if a.key.time_ns < r.bucket_min.val[b.val]
      then r.bucket_min.set b a.key.time_ns else r.bucket_min }
  refine ⟨out, ?_, ⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · simp [fel.RadixFutureEvents.push_bucket, get, push, read, update, shl, lift, out]
    split <;> rfl
  · intro i hi
    simp only [out, Array.set_val_eq] at *
    by_cases same : i = b.val
    · subst i
      simp only [List.getElem_set_self, appended, List.map_append, List.map_singleton]
      have perm := (List.perm_append_comm (l₂ := [project m a])).trans
        ((good.bins b.val bound).cons (project m a))
      simpa [bin] using perm
    · rw [List.getElem_set_ne (Ne.symm same)]
      have old : i < r.buckets.val.length := by simpa using hi
      simpa [bin, Ne.symm same] using good.bins i old
  · rw [show cache out = (cache r).push b.val (project m a) from
        update_cache r a m b atMin v bit shift]
    exact good.cached.push index _ (fits m a)

end FelProof.Live
