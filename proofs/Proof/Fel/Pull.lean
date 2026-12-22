import Proof.Fel.ScatterLoop

/-! # From a detached vector to the partition required by pop

The extracted `pull_next_bucket` takes the selected vector and the empty heap.
It counts the records, may reserve, and may choose an earlier destination for
reuse. After the loop it heapifies one vector and installs the kept prefix.
`Buffered` lists the library operations that it calls.
-/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} {r : Radix H M} {xs : Entries}

/-- What taking the two buffers, clearing the source and reserving space
    must supply at loop entry. Capacity is unobserved. -/
structure Detached (m : Mark) (r : Radix H M) (b t : Nat) (k : Usize) (s : Scan H M) : Prop where
  zero : s.pos = 0#usize
  reuse : k.val < b ∨ k.val = 64
  empty : s.now.val = []
  src : s.src.val.map (project m) = buffer m r b
  bins : ∀ i, buffer m s.r i = if i = b then [] else buffer m r i
  cleared : cache s.r = (cache r).clear b
  floor : s.r.last_time_ns.val = t
  timers : s.r.timers = r.timers

/-- Truncation installs just the prefix at the chosen destination.
    In no-reuse mode the detached allocation may be dropped or cleared. -/
structure Installed (c : Store H M) (m : Mark) (k : Usize) (s : Scan H M)
    (out : Radix H M) : Prop where
  order : Ordered ((c.hs out.current).map (project m))
  heap : (c.hs out.current).Perm s.now.val
  bins : ∀ i, buffer m out i = s.bin m k i
  cache_eq : cache out = cache s.r
  floor : out.last_time_ns = s.r.last_time_ns
  timers : out.timers = s.r.timers

variable {s : Scan H M} {m : Mark} {k : Usize} {t b : Nat}

theorem Detached.initial (start : Detached m r b t k s) (placed : Placed m r xs)
    (low : First xs b t) (i : Nat) :
    s.bin m k i = if i = b then [] else buffer m r i := by
  unfold Scan.bin
  split
  next hit =>
    have lt : i < b := by rcases start.reuse with h | h <;> omega
    have none : bin xs i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact Nat.not_le.mpr lt (low.first (i,a) ((mem_bin ..).mp ha))
    have blank : buffer m r i = [] := ((placed.buffer_perm i).trans (by rw [none])).eq_nil
    simp [start.zero, lt.ne, blank]
  · exact start.bins i

theorem cache_unique {u v : Cache} (hu : Cached u xs) (hv : Cached v xs) : u = v := by
  have word : u.mask = v.mask := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    exact Bool.eq_iff_iff.mpr ((hu.present i).trans (hv.present i).symm)
  have mins : u.minimum = v.minimum := funext fun i => (hu.minimum i).trans (hv.minimum i).symm
  cases u; cases v
  congr

private theorem cached_buffers (out : Radix H M) (checked : Cached (cache out) xs)
    (matchBin : ∀ i, (buffer m out i).Perm (bin xs i)) :
    (∀ i, (cache out).mask.getLsbD i = true ↔ buffer m out i ≠ []) ∧
    ∀ i, (cache out).minimum i =
      ((buffer m out i).map fun a => a.key.timeNs).min?.getD (2^64 - 1) := by
  constructor
  · intro i
    rw [checked.present]
    constructor
    · rintro h no
      obtain ⟨⟨j,a⟩, ha, rfl⟩ := List.mem_map.mp h
      have mem := (matchBin j).symm.subset ((mem_bin xs j a).mpr ha)
      simp [no] at mem
    · intro h
      obtain ⟨a, l, eq⟩ := List.exists_cons_of_ne_nil h
      exact List.mem_map_of_mem ((mem_bin xs i a).mp ((matchBin i).subset (by simp [eq])))
  · intro i
    rw [checked.minimum, min_perm ((matchBin i).map (fun e => e.key.timeNs))]
    rfl

variable (c : Store H M) (m : Mark)

/-- No hypothesis about the loop's contents, chosen capacity, or visit order
    relative to the abstract bin. Every copy uses the actual input vector. -/
theorem scatter_bucket (valid : Shape (c.radix m r xs)) (placed : Placed m r xs)
    (room : xs.length ≤ Usize.max) (b : Nat) (t : U64) (low : First xs b t.val) (k : Usize) (s : Scan H M)
    (start : Detached m r b t.val k s) :
    ∃ after : Scan H M, fel.RadixFutureEvents.scatter_bucket c.heap c.map s.r s.now s.src t k =
        ok after.result ∧ after.pos.val ≤ after.src.val.length ∧
      Scattered m k t s after (s.src.val.map (project m)) ∧
      ∀ out, Installed c m k after out → Buffers c m r out b t.val := by
  let q := c.radix m r xs
  let es := s.src.val.map (project m)
  have perm : es.Perm (bin xs b) := by rw [show es = _ from start.src]; exact placed.buffer_perm _
  have plain : ∀ a ∈ es, a.kind ≠ .retransmissionTimeout ∧ t.val ≤ a.key.timeNs := by
    intro a ha
    have mem := (mem_bin ..).mp (perm.subset ha)
    exact ⟨(valid.future _ mem).2.1, low.least _ mem⟩
  have fit : ∀ a ∈ es, a.key.timeNs < 2^64 := by
    intro a ha
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp ha
    exact fits _ _
  have cap (i : Nat) : (s.bin m k i).length + s.src.val.length ≤ Usize.max := by
    have cut : (s.bin m k i).Perm (bin (otherBins xs b) i) := by
      rw [start.initial placed low, bin_clear]
      split
      · exact .refl _
      · exact placed.buffer_perm _
    have total : (bin xs b).length + (otherBins xs b).length = xs.length := by
      simpa [bin, otherBins] using (List.filter_append_perm (fun x => x.1 == b) xs).length_eq
    have count : s.src.val.length = (bin xs b).length := by simpa [es] using perm.length_eq
    have small : (bin (otherBins xs b) i).length ≤ (otherBins xs b).length := by
      simp only [bin, List.length_map]
      exact List.length_filter_le _ _
    rw [cut.length_eq, count]
    omega
  obtain ⟨after, call, effect, safe⟩ := scatter_loop c m k t s.src.val s 0#usize
    (by simp) (by simp [start.zero]) (by simp) (by simp [start.empty]) cap
    (fun a ha => plain (project m a) (List.mem_map_of_mem ha))
  refine ⟨after, ?_, safe, effect, ?_⟩
  · simpa only [fel.RadixFutureEvents.scatter_bucket, start.zero] using call
  intro out done
  have finalBins (i : Nat) : buffer m out i =
      (if i = b then [] else buffer m r i) ++ es.filter (keepAt t.val i) := by
    rw [done.bins, effect.bins, start.initial placed low]
  have finalCache : Cached (cache out) (scatter (reset q b t.val) es).later := by
    rw [done.cache_eq, effect.word, start.cleared]
    exact Cached.move (q := reset q b t.val) (placed.cached.clear (low.at_index valid).2.2) es fit
  have byBin := (scatter_bins (reset q b t.val) t.val rfl es plain).2
  have correspondence (i : Nat) : (buffer m out i).Perm (bin (scatter (reset q b t.val) es).later i) := by
    have cleared : (if i = b then [] else buffer m r i).Perm (bin (reset q b t.val).later i) := by
      change List.Perm _ (bin (otherBins xs b) i)
      rw [bin_clear]
      split
      · exact .refl _
      · exact placed.buffer_perm _
    rw [finalBins]
    exact List.perm_append_comm.trans ((cleared.append_left _).trans (byBin i).symm)
  obtain ⟨mask, mins⟩ := cached_buffers out finalCache correspondence
  refine ⟨by rw [done.floor, effect.floor, start.floor],
    done.timers.trans (effect.timers.trans start.timers), done.order, ?_, ?_, mask, mins⟩
  · have heap := done.heap.map (project m)
    rw [effect.now, start.empty, List.map_nil, List.nil_append, start.src] at heap
    exact heap
  · intro i
    rw [finalBins, show es = _ from start.src]
    exact List.perm_append_comm

/-- The library operations on the buffers of a pull and of the export. Each one
    succeeds, as every allocation does. A capacity can be any number, so no
    policy about buffers can change a result. -/
structure Buffered (ops : Storage H M) : Prop where
  capacity : ∀ v, ∃ n, ops.capacity v = ok n
  bucket : ∀ r (b : Usize), b.val < 64 → ∃ n, ops.bucket_capacity r b = ok n
  reserve : ∀ v (n : Usize), v.val.length + n.val ≤ Usize.max → ops.reserve_exact v n = ok v
  current : ∀ v (n : Usize), v.val.length + n.val ≤ Usize.max → ops.reserve_current v n = ok v
  truncate : ∀ v (n : Usize), ∃ w, ops.truncate v n = ok w ∧ w.val = v.val.take n.val
  shrink : ∀ v, ops.shrink_to_fit v = ok v

omit c m in
theorem detach (v : alloc.vec.Vec Raw) : fel.detach v = ok (v, alloc.vec.Vec.new Raw) := rfl

omit c m in
/-- The counts are bounded by the number of records read, so no sum overflows. -/
private theorem count_loop (t : U64) (v : alloc.vec.Vec Raw)
    (low : ∀ a ∈ v.val, t.val ≤ a.key.time_ns.val) (n : Nat) :
    ∀ (counts : Array Usize 64#usize) (now read : Usize), v.val.length - read.val = n →
      (∀ x ∈ counts.val, x.val ≤ read.val) → now.val ≤ read.val → read.val ≤ v.val.length →
      ∃ counts' now', fel.RadixFutureEvents.pull_next_bucket_loop0 t v counts now read =
        ok (counts', now') := by
  induction n with
  | zero =>
    intro counts now read left _ _ le
    have done : ¬ read < alloc.vec.Vec.len v := by
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    exact ⟨counts, now, by rw [fel.RadixFutureEvents.pull_next_bucket_loop0.eq_1, ite_eq_right done]⟩
  | succ n ih =>
    intro counts now read left some more le
    have inside : read.val < v.val.length := by omega
    have guard : read < alloc.vec.Vec.len v := by
      simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] using inside
    have cap := v.property
    obtain ⟨e, get, here⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v read inside)
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := read) (y := 1#usize) (by simp; omega))
    have inc : next.val = read.val + 1 := by simpa using val
    have ge : t.val ≤ e.key.time_ns.val := low e (here ▸ List.getElem_mem inside)
    by_cases eq : e.key.time_ns = t
    · obtain ⟨sum, add, total⟩ := Protocols.success
        (Usize.add_spec (x := now) (y := 1#usize) (by simp; omega))
      have here : sum.val = now.val + 1 := by simpa using total
      obtain ⟨cs, k, run⟩ := ih counts sum next (by omega)
        (fun x mem => (some x mem).trans (by omega)) (by omega) (by omega)
      refine ⟨cs, k, ?_⟩
      rw [fel.RadixFutureEvents.pull_next_bucket_loop0.eq_1, ite_eq_left guard]
      simp only [alloc.vec.Vec.index_slice_index, get, bind_ok, ite_eq_left eq, add, uncurry, step]
      exact run
    · have lt : t.val < e.key.time_ns.val :=
        Nat.lt_of_le_of_ne ge fun same => eq ((UScalar.eq_equiv ..).mpr same.symm)
      obtain ⟨b, dst, _, range⟩ := bucket_index _ _ lt
      have bound : b.val < counts.val.length := by simpa using range
      obtain ⟨_, old, rfl⟩ := Protocols.success
        (Array.index_usize_spec counts b (by simpa using range))
      have small := some _ (List.getElem_mem bound)
      obtain ⟨sum, add, total⟩ := Protocols.success
        (Usize.add_spec (x := counts.val[b.val]) (y := 1#usize) (by simp; omega))
      have here : sum.val = (counts.val[b.val]).val + 1 := by simpa using total
      obtain ⟨_, write, rfl⟩ := Protocols.success
        (Array.update_spec counts b sum (by simpa using range))
      obtain ⟨cs, k, run⟩ := ih (counts.set b sum) now next (by omega)
        (fun x mem => by
          rw [Array.set_val_eq] at mem
          rcases List.mem_or_eq_of_mem_set mem with old | rfl
          · exact (some x old).trans (by omega)
          · omega) (by omega) (by omega)
      refine ⟨cs, k, ?_⟩
      rw [fel.RadixFutureEvents.pull_next_bucket_loop0.eq_1, ite_eq_left guard]
      simp only [alloc.vec.Vec.index_slice_index, get, bind_ok, ite_eq_right eq, dst, old, add, write,
        uncurry, step]
      exact run

omit c m in
/-- The kept destination is below the pulled bucket, or 64 for none. -/
private theorem choose_loop {ops : Storage H M} (lib : Buffered ops) (r : Radix H M) (b : Usize)
    (range : b.val < 64) (counts : Array Usize 64#usize) (n : Nat) :
    ∀ (keep most dst : Usize), b.val - dst.val = n → (keep.val < b.val ∨ keep.val = 64) →
      ∃ k, fel.RadixFutureEvents.pull_next_bucket_loop1 ops r.last_time_ns r.current r.buckets
          r.bucket_min r.non_empty r.timers b counts keep most dst = ok k ∧
        (k.val < b.val ∨ k.val = 64) := by
  induction n with
  | zero =>
    intro keep most dst left ok'
    have done : ¬ dst < b := by rw [UScalar.lt_equiv]; omega
    exact ⟨keep, by rw [fel.RadixFutureEvents.pull_next_bucket_loop1.eq_1, ite_eq_right done], ok'⟩
  | succ n ih =>
    intro keep most dst left ok'
    have lt : dst.val < b.val := by omega
    have guard : dst < b := (UScalar.lt_equiv ..).mpr lt
    obtain ⟨count, get, _⟩ := Protocols.success
      (Array.index_usize_spec counts dst (by simpa using lt.trans range))
    obtain ⟨size, room⟩ := lib.bucket r dst (lt.trans range)
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := dst) (y := 1#usize) (by simp; scalar_tac))
    have inc : next.val = dst.val + 1 := by simpa using val
    rw [fel.RadixFutureEvents.pull_next_bucket_loop1.eq_1, ite_eq_left guard]
    by_cases more : count > most
    · by_cases grow : count > size
      · obtain ⟨k, run, fine⟩ := ih dst count next (by omega) (.inl lt)
        exact ⟨k, by
          simp only [get, bind_ok, ite_eq_left more, room, ite_eq_left grow, uncurry, step]; exact run, fine⟩
      · obtain ⟨k, run, fine⟩ := ih keep most next (by omega) ok'
        exact ⟨k, by
          simp only [get, bind_ok, ite_eq_left more, room, ite_eq_right grow, uncurry, step]; exact run, fine⟩
    · obtain ⟨k, run, fine⟩ := ih keep most next (by omega) ok'
      exact ⟨k, by
        simp only [get, bind_ok, ite_eq_right more, uncurry, step]; exact run, fine⟩

omit c m in
private theorem set_self {α : Type} {n : Usize} (a : Array α n) (i : Usize) (h : i.val < a.val.length) :
    a.set i (a.val[i.val]) = a := by
  apply (Array.eq_iff ..).mpr
  rw [Array.set_val_eq]
  exact List.set_getElem_self h

omit c m in
/-- Every reservation is in an empty bucket and changes no record. -/
private theorem reserve_loop {ops : Storage H M} (lib : Buffered ops) (a : Array (alloc.vec.Vec Raw) 64#usize)
    (b : Usize) (range : b.val < 64) (counts : Array Usize 64#usize) (keep : Usize)
    (blank : ∀ i (h : i < a.val.length), i < b.val → (a.val[i]'h).val = []) (n : Nat) :
    ∀ dst : Usize, b.val - dst.val = n →
      fel.RadixFutureEvents.pull_next_bucket_loop2 ops a b counts keep dst = ok a := by
  induction n with
  | zero =>
    intro dst left
    have done : ¬ dst < b := by rw [UScalar.lt_equiv]; omega
    rw [fel.RadixFutureEvents.pull_next_bucket_loop2.eq_1, ite_eq_right done]
  | succ n ih =>
    intro dst left
    have lt : dst.val < b.val := by omega
    have guard : dst < b := (UScalar.lt_equiv ..).mpr lt
    have bound : dst.val < a.val.length := by simpa using lt.trans range
    obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
      (Array.index_mut_usize_spec a dst (by simpa using lt.trans range))
    obtain ⟨count, read, _⟩ := Protocols.success
      (Array.index_usize_spec counts dst (by simpa using lt.trans range))
    have same := lib.reserve (a.val[dst.val]) count
      (by rw [blank dst.val bound lt]; simp; scalar_tac)
    obtain ⟨next, step, val⟩ := Protocols.success
      (Usize.add_spec (x := dst) (y := 1#usize) (by simp; scalar_tac))
    have run := ih next (by have : next.val = dst.val + 1 := by simpa using val
                            omega)
    rw [fel.RadixFutureEvents.pull_next_bucket_loop2.eq_1]
    by_cases skip : dst = keep
    · simp [skip] at *
      simp [guard, step, run]
    · simp [guard, skip, get, read, same, set_self a dst bound, step, run]

omit c in
private theorem buffer_put (r out : Radix H M) (b : Usize) (range : b.val < 64) (v : alloc.vec.Vec Raw)
    (put : out.buckets = r.buckets.set b v) (i : Nat) :
    buffer m out i =
      if i = b.val then v.val.map (project m) else buffer m r i := by
  have bound : b.val < r.buckets.val.length := by simpa using range
  by_cases same : i = b.val
  · subst i
    simp [buffer, put, Array.set_val_eq, List.getElem?_set_self bound]
  · simp [buffer, put, Array.set_val_eq, List.getElem?_set_ne (Ne.symm same), same]

/-- **The extracted pull makes the partition.** Nothing about the buffers is assumed
    except the library operations. -/
theorem pull_next_bucket {ops : Storage H M} (lib : Buffered ops)
    (valid : Shape (c.radix m r xs)) (placed : Placed m r xs) (room : xs.length ≤ Usize.max)
    (b : Usize) (t : U64) (idle : c.hs r.current = []) (low : First xs b.val t.val) :
    ∃ out, fel.RadixFutureEvents.pull_next_bucket c.heap c.map ops r b t = ok out ∧
      Buffers c m r out b.val t.val := by
  have range : b.val < 64 := (low.at_index valid).2.2
  have bound : b.val < r.buckets.val.length := by simpa using range
  have atMin : b.val < r.bucket_min.val.length := by simpa using range
  obtain ⟨⟨_,_⟩, mins, rfl, rfl⟩ := Protocols.success
    (Array.index_mut_usize_spec r.bucket_min b (by simpa using range))
  obtain ⟨⟨_,_⟩, bins, rfl, rfl⟩ := Protocols.success
    (Array.index_mut_usize_spec r.buckets b (by simpa using range))
  obtain ⟨bit, shl, _, shift⟩ := Protocols.success (U64.ShiftLeft_spec (1#u64) b range)
  obtain ⟨now, left, taken, same⟩ := c.detach r.current (by rw [idle]; simp)
  have none : now.val = [] := by rw [idle] at same; exact same.eq_nil
  let src := r.buckets.val[b.val]
  let r₁ : Radix H M := { r with
    last_time_ns := t, current := left, buckets := r.buckets.set b (alloc.vec.Vec.new Raw),
    bucket_min := r.bucket_min.set b core.num.U64.MAX, non_empty := r.non_empty &&& ~~~bit }
  have cut (i : Nat) : buffer m r₁ i = if i = b.val then [] else buffer m r i := by
    simpa using buffer_put m r r₁ b range (alloc.vec.Vec.new Raw) rfl i
  have clean : cache r₁ = (cache r).clear b.val := by
    unfold cache Cache.clear
    congr 1
    · exact congrArg (fun z : BitVec 64 => (show BitVec 64 from r.non_empty.bv) &&& ~~~z) shift
    · funext i
      by_cases hit : i = b.val
      · subst i
        simp [r₁, Array.set_val_eq, List.getElem?_set_self atMin]
        rfl
      · simp [r₁, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hit), hit]
  have drained : src.val.map (project m) = buffer m r b.val := by
    simp [buffer, List.getElem?_eq_getElem bound, src]
  have start (k : Usize) (reuse : k.val < b.val ∨ k.val = 64) :
      Detached m r b.val t.val k (⟨0#usize, r₁, now, src⟩ : Scan H M) :=
    ⟨rfl, reuse, none, drained, cut, clean, rfl, rfl⟩
  obtain ⟨size, first⟩ := lib.capacity (r.buckets.val[b.val])
  -- every record that stays in a bucket goes strictly down
  have down : (src.val.map (project m)).filter (keepAt t.val b.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e mem
    rw [drained] at mem
    rcases low.destination valid e ((placed.buffer_perm _).subset mem) with eq | ⟨_, lt⟩
    · simp [keepAt, eq]
    · simp [keepAt, lt.ne]
  by_cases small : size ≤ fel.MAX_RETAINED_BUCKET_CAPACITY
  · obtain ⟨after, call, safe, effect, make⟩ :=
      scatter_bucket c m valid placed room b.val t low 64#usize _ (start 64#usize (.inr rfl))
    obtain ⟨⟨_,_⟩, again, rfl, rfl⟩ := Protocols.success
      (Array.index_mut_usize_spec after.r.buckets b (by simpa using range))
    obtain ⟨_, put, rfl⟩ := Protocols.success
      (Array.update_spec after.r.buckets b (alloc.vec.Vec.new Raw) (by simpa using range))
    obtain ⟨h, heap, perm, order⟩ := c.heapify after.now
    have self := set_self after.r.buckets b (by simpa using range)
    refine ⟨{ after.r with current := h, buckets := after.r.buckets.set b (alloc.vec.Vec.new Raw) },
      ?_, make _ ⟨order m, perm, ?_, rfl, rfl, rfl⟩⟩
    · have called : fel.RadixFutureEvents.scatter_bucket c.heap c.map r₁ now src t 64#usize =
        ok (after.pos, after.r, after.now, after.src) := call
      simp only [fel.RadixFutureEvents.pull_next_bucket, mins, shl, lift, taken, bins, detach, first,
        bind_ok, uncurry, ite_eq_left small]
      erw [called]
      simp [alloc.vec.Vec.clear, range, again, put, self, heap]
    · intro i
      have plain : ∀ s : Scan H M, s.bin m 64#usize i = buffer m s.r i := by
        intro s
        have never : ¬(i = (64#usize : Usize).val ∧ i < 64) := by
          intro h; have : (64#usize : Usize).val = 64 := rfl; omega
        exact ite_eq_right never
      rw [buffer_put m after.r _ b range _ rfl, plain]
      split
      next hit =>
        have gone := effect.bins i
        rw [plain, plain, hit, down, List.append_nil] at gone
        rw [hit, gone, cut]
        simp
      · rfl
  · have above : ∀ a ∈ src.val, t.val ≤ a.key.time_ns.val := by
      intro a mem
      have there : project m a ∈ buffer m r b.val := drained ▸ List.mem_map_of_mem mem
      exact low.least _ ((mem_bin ..).mp ((placed.buffer_perm _).subset there))
    obtain ⟨counts, held, count⟩ := count_loop t src above _ (Array.repeat 64#usize 0#usize)
      0#usize 0#usize rfl (fun x mem => by
        have zero : x = 0#usize := List.eq_of_mem_replicate (n := 64) (by simpa using mem)
        rw [zero]) le_rfl (Nat.zero_le _)
    obtain ⟨k, choose, reuse⟩ := choose_loop lib r₁ b range counts _ 64#usize 0#usize 0#usize rfl
      (.inr rfl)
    have grown := lib.current now held (by rw [none]; simp; scalar_tac)
    have blank : ∀ i (h : i < r₁.buckets.val.length), i < b.val → (r₁.buckets.val[i]'h).val = [] := by
      intro i h lt
      have empty : buffer m r₁ i = [] := by
        rw [cut, ite_eq_right lt.ne]
        have no : bin xs i = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
          Nat.not_le.mpr lt (low.first (i,a) ((mem_bin ..).mp ha))
        exact ((placed.buffer_perm i).trans (by rw [no])).eq_nil
      simpa [buffer, List.getElem?_eq_getElem h] using empty
    have reserved := reserve_loop lib r₁.buckets b range counts k blank _ 0#usize rfl
    obtain ⟨after, call, safe, effect, make⟩ :=
      scatter_bucket c m valid placed room b.val t low k _ (start k reuse)
    obtain ⟨h, heap, perm, order⟩ := c.heapify after.now
    have called : fel.RadixFutureEvents.scatter_bucket c.heap c.map r₁ now src t k =
      ok (after.pos, after.r, after.now, after.src) := call
    by_cases keep : k.val < b.val
    · have inside : k.val < 64 := keep.trans range
      obtain ⟨kept, trim, prefix'⟩ := lib.truncate after.src after.pos
      obtain ⟨held', read⟩ := lib.capacity kept
      obtain ⟨half, divide, quotient⟩ := Protocols.success
        (Usize.div_spec held' (y := 2#usize) (by simp))
      have split : half.val = held'.val / 2 := by simpa using quotient
      obtain ⟨rest, sub, _⟩ := Protocols.success
        (Usize.sub_spec (x := held') (y := half) (by omega))
      obtain ⟨⟨_,_⟩, again, rfl, rfl⟩ := Protocols.success
        (Array.index_mut_usize_spec after.r.buckets k (by simpa using inside))
      obtain ⟨_, put, rfl⟩ := Protocols.success
        (Array.update_spec after.r.buckets k kept (by simpa using inside))
      have self := set_self after.r.buckets k (by simpa using inside)
      have chosen : k < 64#usize := (UScalar.lt_equiv ..).mpr inside
      refine ⟨{ after.r with current := h, buckets := after.r.buckets.set k kept },
        ?_, make _ ⟨order m, perm, ?_, rfl, rfl, rfl⟩⟩
      · simp only [fel.RadixFutureEvents.pull_next_bucket, mins, shl, lift, taken, bins, detach, first,
          bind_ok, uncurry, ite_eq_right small]
        erw [count]; simp only [bind_ok, uncurry]
        erw [choose]; simp only [bind_ok, grown]
        erw [reserved]; simp only [bind_ok]
        erw [called]
        simp [chosen, inside, trim, read, divide, sub, lib.shrink, again, put, self, heap]
      · intro i
        rw [buffer_put m after.r _ k inside _ rfl, Scan.bin, prefix']
        by_cases hit : i = k.val
        · simp [hit, inside]
        · simp [hit]
    · have off : k.val = 64 := by omega
      have none' : ¬ k < 64#usize := by rw [UScalar.lt_equiv]; change ¬ k.val < 64; omega
      refine ⟨{ after.r with current := h }, ?_, make _ ⟨order m, perm, ?_, rfl, rfl, rfl⟩⟩
      · simp only [fel.RadixFutureEvents.pull_next_bucket, mins, shl, lift, taken, bins, detach, first,
          bind_ok, uncurry, ite_eq_right small]
        erw [count]; simp only [bind_ok, uncurry]
        erw [choose]; simp only [bind_ok, grown]
        erw [reserved]; simp only [bind_ok]
        erw [called]
        simp [off, heap]
      · intro i
        have never : ¬(i = k.val ∧ i < 64) := by omega
        rw [Scan.bin, ite_eq_right never]
        rfl

theorem moves {ops : Storage H M} (lib : Buffered ops) (placed : Placed m r xs)
    (valid : Shape (c.radix m r xs)) (room : xs.length ≤ Usize.max) : Move c m ops r xs := by
  apply move_of_buffers placed valid
  intro b t empty low _
  exact pull_next_bucket c m lib valid placed room b t empty (lowest_spec low)

end FelProof.Live
