import Proof.Fel.Redistribute

/-! # The in-place scatter used in both branches of the Scalar radix pull

The read index advances once per input. The write index counts just the
entries reusing the detached buffer. Its prefix represents the destination
until the final truncate. The same invariant applies with no reused bin.
-/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type}

structure Scan (H M : Type) where
  pos : Usize
  r : Radix H M
  now : alloc.vec.Vec Raw
  src : alloc.vec.Vec Raw

def Scan.result (s : Scan H M) := (s.pos, s.r, s.now, s.src)

/-- A reused destination is strictly below the source. 64 selects no bin. -/
def Scan.bin (s : Scan H M) (m : Mark) (k : Usize) (i : Nat) :=
  if i = k.val ∧ i < 64 then (s.src.val.take s.pos.val).map (project m)
  else buffer m s.r i

structure Scattered (m : Mark) (k : Usize) (t : U64)
    (s out : Scan H M) (es : List Event) : Prop where
  now : out.now.val.map (project m) = s.now.val.map (project m) ++ es.filter (atTime t.val)
  bins : ∀ i, out.bin m k i = s.bin m k i ++ es.filter (keepAt t.val i)
  word : cache out.r = (cache s.r).move (some t.val) es
  floor : out.r.last_time_ns = s.r.last_time_ns
  timers : out.r.timers = s.r.timers

variable {m : Mark} {k : Usize} {t : U64} {s u v : Scan H M} {es : List Event}

theorem Scattered.cons {e : Event} (h : Scattered m k t s u [e])
    (rest : Scattered m k t u v es) : Scattered m k t s v (e :: es) := by
  refine ⟨?_, fun i => ?_, ?_, rest.floor.trans h.floor, rest.timers.trans h.timers⟩
  · rw [rest.now, h.now, List.append_assoc, ← List.filter_append]
    rfl
  · rw [rest.bins, h.bins, List.append_assoc, ← List.filter_append]
    rfl
  · rw [rest.word, h.word]
    rfl

private def stamp (r : Radix H M) (a : Raw) (b : Usize)
    (h : b.val < r.bucket_min.val.length) (bit : U64) : Radix H M :=
  { r with
    non_empty := r.non_empty ||| bit,
    bucket_min := if a.key.time_ns < r.bucket_min.val[b.val]
      then r.bucket_min.set b a.key.time_ns else r.bucket_min }

private theorem stamp_cache (r : Radix H M) (a : Raw) (m : Mark) (b : Usize)
    (h : b.val < r.bucket_min.val.length) (bit : U64) (shift : bit.bv = 1#64 <<< b.val)
    (d : b.val < r.buckets.val.length) :
    cache (stamp r a b h bit) = (cache r).push b.val (project m a) :=
  update_cache r a m b h r.buckets.val[b.val] bit shift

private theorem later_cache (r : Radix H M) (a : Raw) (m : Mark)
    (plain : kind a.kind ≠ .retransmissionTimeout)
    (lt : t.val < a.key.time_ns.val) (b : Usize)
    (idx : b.val = bucket t.val a.key.time_ns.val) :
    (cache r).move (some t.val) [project m a] = (cache r).push b.val (project m a) := by
  simp [Cache.move, Cache.record, plain, key, lt, idx]

private theorem keep_filter (a : Raw) (m : Mark) (lt : t.val < a.key.time_ns.val)
    (b : Usize) (idx : b.val = bucket t.val a.key.time_ns.val) (i : Nat) :
    [project m a].filter (keepAt t.val i) = if i = b.val then [project m a] else [] := by
  by_cases eq : i = b.val
  · simp [keepAt, key, lt.ne', eq, idx]
  · simp [keepAt, key, lt.ne', ← idx, Ne.symm eq, eq]

private theorem buffer_set (r : Radix H M) (m : Mark) (b : Usize)
    (bound : b.val < r.buckets.val.length) (a : Raw) (p : alloc.vec.Vec Raw)
    (push : p.val = r.buckets.val[b.val].val ++ [a]) (i : Nat) :
    buffer m {r with buckets := r.buckets.set b p} i =
      buffer m r i ++ if i = b.val then [project m a] else [] := by
  by_cases same : i = b.val
  · subst i
    simp [buffer, Array.set_val_eq, List.getElem?_eq_getElem bound, List.getElem?_set_self bound, push]
  · simp [buffer, Array.set_val_eq, List.getElem?_set_ne (Ne.symm same), same]

variable (c : Store H M) (m : Mark)

/-- Exact vector writes, occupancy and minimum updates. This includes the
    equality case of writing the element just read. -/
theorem scatter_item (s : Scan H M) (t : U64) (k : Usize) (a : Raw)
    (plain : kind a.kind ≠ .retransmissionTimeout) (low : t.val ≤ a.key.time_ns.val)
    (write : s.pos.val < s.src.val.length) (space : s.now.val.length < Usize.max)
    (room : ∀ i, (s.bin m k i).length < Usize.max) :
    ∃ out : Scan H M, fel.RadixFutureEvents.scatter_item c.heap c.map s.r s.now s.src t k s.pos a =
      ok out.result ∧ Scattered m k t s out [project m a] ∧
      out.pos.val ≤ s.pos.val + 1 ∧ out.src.val.length = s.src.val.length ∧
      ∀ n, s.pos.val < n → out.src.val.drop n = s.src.val.drop n := by
  by_cases eq : a.key.time_ns = t
  · obtain ⟨now, put, appended⟩ := Protocols.success (alloc.vec.Vec.push_spec s.now a space)
    refine ⟨{s with now}, by simp [fel.RadixFutureEvents.scatter_item, eq, put, Scan.result],
      ⟨?_, ?_, ?_, rfl, rfl⟩, Nat.le_succ _, rfl, fun _ _ => rfl⟩
    · simp [appended, atTime, key, eq]
    · intro i
      simp [Scan.bin, keepAt, key, eq]
    · simp [Cache.move, Cache.record, key, eq]
  have lt : t.val < a.key.time_ns.val := Nat.lt_of_le_of_ne low
    (fun same => eq ((UScalar.eq_equiv ..).mpr same.symm))
  obtain ⟨b, dst, idx, range⟩ := bucket_index _ _ lt
  have bound : b.val < s.r.buckets.val.length := by simpa using range
  have atMin : b.val < s.r.bucket_min.val.length := by simpa using range
  obtain ⟨_, read, rfl⟩ := Protocols.success
    (Array.index_usize_spec s.r.bucket_min b (by simpa using range))
  obtain ⟨_, update, rfl⟩ := Protocols.success
    (Array.update_spec s.r.bucket_min b a.key.time_ns (by simpa using range))
  obtain ⟨bit, shl, _, shift⟩ := Protocols.success (U64.ShiftLeft_spec (1#u64) b range)
  have nc := later_cache s.r a m plain lt b idx
  have empty : [project m a].filter (atTime t.val) = [] := by simp [atTime, key, lt.ne']
  by_cases reuse : b = k
  · subst k
    obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
      (alloc.vec.Vec.index_mut_usize_spec s.src s.pos write)
    have cap := s.src.property
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := s.pos) (y := 1#usize) (by simp; omega))
    have inc : next.val = s.pos.val + 1 := by simpa using val
    let out : Scan H M := ⟨next, stamp s.r a b atMin bit, s.now, s.src.set s.pos a⟩
    refine ⟨out, ?_, ⟨by simp [out, empty], ?_, (stamp_cache s.r a m b atMin bit shift bound).trans nc.symm,
      rfl, rfl⟩, inc.le, by simp [out, alloc.vec.Vec.set_val_eq], ?_⟩
    · simp [fel.RadixFutureEvents.scatter_item, eq, dst, get, step, read, update, shl, lift,
        out, stamp, Scan.result]
      split <;> rfl
    · intro i
      rw [keep_filter a m lt b idx]
      by_cases hit : i = b.val
      · subst i
        simp only [out, Scan.bin, true_and, range, ↓reduceIte, alloc.vec.Vec.set_val_eq, inc]
        rw [List.take_add_one, List.take_set_of_le le_rfl]
        simp [write]
      · simp [out, Scan.bin, hit, buffer, stamp]
    · intro n hn
      simp only [out, alloc.vec.Vec.set_val_eq]
      exact List.drop_set_of_lt hn
  · have ne : b.val ≠ k.val := fun h => reuse ((UScalar.eq_equiv ..).mpr h)
    have sp : s.r.buckets.val[b.val].val.length < Usize.max := by
      simpa [Scan.bin, ne, buffer, List.getElem?_eq_getElem bound] using room b.val
    obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
      (Array.index_mut_usize_spec s.r.buckets b (by simpa using range))
    obtain ⟨p, put, appended⟩ := Protocols.success (alloc.vec.Vec.push_spec _ a sp)
    let r := { s.r with buckets := s.r.buckets.set b p }
    let out : Scan H M := { s with r := stamp r a b atMin bit }
    refine ⟨out, ?_, ⟨by simp [out, empty], ?_, (stamp_cache s.r a m b atMin bit shift bound).trans nc.symm,
      rfl, rfl⟩, Nat.le_succ _, rfl, fun _ _ => rfl⟩
    · simp [fel.RadixFutureEvents.scatter_item, eq, dst, reuse, get, put, read, update, shl, lift,
        out, r, stamp, Scan.result]
      split <;> rfl
    · intro i
      rw [keep_filter a m lt b idx]
      unfold Scan.bin
      split
      next hit =>
        have miss : i ≠ b.val := by rw [hit.1]; exact Ne.symm ne
        simp [miss, out]
      · exact buffer_set s.r m b bound a p appended i

end FelProof.Live
