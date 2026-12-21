import Proof.Fel.ScatterLoop

/-! # From a detached vector to the partition required by pop

The wrapper takes ownership of the selected vector and an empty heap.
It may reserve arbitrarily and choose any earlier destination for reuse.
After the loop it heapifies one vector and installs the returned prefix.
The wrapper makes no claims about which records go to which destination
or which bits or minima should be set. These follow from the extracted loop.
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

/-- At the Rust boundary only allocation, transfer of the selected
    buffers and the binding of the extracted call are left to review. -/
def PullAdapter (ops : Storage H M) (r : Radix H M) (xs : Entries) : Prop :=
  ∀ (b : Usize) (t : U64), c.hs r.current = [] → lowest xs = some (b.val, t.val) →
    (c.radix m r xs).timers.head?.any (fun a => a.key.timeNs < t.val) ≠ true →
    ∃ k s, Detached m r b.val t.val k s ∧
      ∀ after : Scan H M, fel.RadixFutureEvents.scatter_bucket c.heap c.map s.r s.now s.src t k =
        ok after.result → after.pos.val ≤ after.src.val.length →
        Scattered m k t s after (s.src.val.map (project m)) →
        ∃ out, ops.pull_next_bucket r b t = ok out ∧ Installed c m k after out

theorem move_of_adapter (ops : Storage H M) (placed : Placed m r xs)
    (valid : Shape (c.radix m r xs)) (room : xs.length ≤ Usize.max)
    (adapter : PullAdapter c m ops r xs) : Move c m ops r xs := by
  apply move_of_buffers placed valid
  intro b t empty low go
  obtain ⟨k, s, start, finish⟩ := adapter b t empty low go
  obtain ⟨after, call, safe, effect, partition⟩ :=
    scatter_bucket c m valid placed room b.val t (lowest_spec low) k s start
  obtain ⟨out, pulled, done⟩ := finish after call safe effect
  exact ⟨out, pulled, partition out done⟩

end FelProof.Live
