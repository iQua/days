import Proof.Fel.Read
import Proof.Fel.Buffer

/-! # The buffer contract sufficing for a pull

The Rust loop may reuse any one destination, and need not visit a bucket in
model order. The contract below observes the actual vectors, heap, word
and minima after the operation. It makes no claim about the abstract queue.
-/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} {r out : Radix H M} {m : Mark} {xs : Entries}

def buffer (m : Mark) (r : Radix H M) (i : Nat) : List Event :=
  ((r.buckets.val[i]?).map fun v => v.val.map (project m)).getD []

theorem Placed.buffer_perm (p : Placed m r xs) (i : Nat) :
    (buffer m r i).Perm (bin xs i) := by
  by_cases hi : i < r.buckets.val.length
  · simpa only [buffer, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      using p.bins i hi
  · have large : ¬ i < 64 := by simpa using hi
    have empty : bin xs i = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
      large (p.bound ((mem_bin ..).mp ha))
    simp [buffer, List.getElem?_eq_none (Nat.le_of_not_gt hi), empty]

def atTime (t : Nat) (a : Event) := decide (a.key.timeNs = t)

/-- The old source is cleared. Each occurrence goes to the heap or to
    one destination vector. Caches describe the output vectors themselves. -/
structure Buffers (c : Store H M) (m : Mark) (r out : Radix H M) (b t : Nat) : Prop where
  floor : out.last_time_ns.val = t
  timers : out.timers = r.timers
  order : Ordered ((c.hs out.current).map (project m))
  heap : ((c.hs out.current).map (project m)).Perm ((buffer m r b).filter (atTime t))
  bins : ∀ i, (buffer m out i).Perm
    ((buffer m r b).filter (keepAt t i) ++ if i = b then [] else buffer m r i)
  mask : ∀ i, (cache out).mask.getLsbD i = true ↔ buffer m out i ≠ []
  minima : ∀ i, (cache out).minimum i =
    ((buffer m out i).map fun a => a.key.timeNs).min?.getD (2^64 - 1)

theorem scatter_bins (q : Layout) (t : Nat) (fl : q.floor = some t) (es : List Event)
    (plain : ∀ a ∈ es, a.kind ≠ .retransmissionTimeout ∧ t ≤ a.key.timeNs) :
    (scatter q es).heap.Perm (es.filter (atTime t) ++ q.heap) ∧
    ∀ i, (bin (scatter q es).later i).Perm (es.filter (keepAt t i) ++ bin q.later i) := by
  induction es generalizing q with
  | nil => simp [scatter]
  | cons a es ih =>
    obtain ⟨tag, ge⟩ := plain a List.mem_cons_self
    obtain ⟨heap, bins⟩ := ih (q.put a) (by rw [put_floor, fl])
      (fun x hx => plain x (List.mem_cons_of_mem _ hx))
    change (scatter (q.put a) es).heap.Perm _ ∧ ∀ i, (bin (scatter (q.put a) es).later i).Perm _
    rcases Nat.eq_or_lt_of_le ge with eq | lt
    · have added : (q.put a).heap = insertEvent a q.heap := by
        simp [Layout.put, tag, Layout.base, fl, eq]
      have same : (q.put a).later = q.later := by simp [Layout.put, tag, Layout.base, fl, eq]
      constructor
      · rw [added] at heap
        rw [List.filter_cons_of_pos (show atTime t a = true by simp [atTime, eq]), List.cons_append]
        exact heap.trans (((insertEvent_perm_cons ..).append_left _).trans List.perm_middle)
      · intro i
        rw [List.filter_cons_of_neg (show keepAt t i a ≠ true by simp [keepAt, eq]), ← same]
        exact bins i
    · have same : (q.put a).heap = q.heap := by simp [Layout.put, tag, Layout.base, fl, lt]
      have added : (q.put a).later = (bucket t a.key.timeNs,a) :: q.later := by
        simp [Layout.put, tag, Layout.base, fl, lt]
      constructor
      · rw [List.filter_cons_of_neg (show atTime t a ≠ true by simp [atTime, lt.ne']), ← same]
        exact heap
      · intro i
        have moved := bins i
        rw [added] at moved
        by_cases hit : bucket t a.key.timeNs = i
        · have head : bin ((bucket t a.key.timeNs,a) :: q.later) i = a :: bin q.later i := by
            simp [bin, hit]
          rw [head] at moved
          rw [List.filter_cons_of_pos (show keepAt t i a = true by simp [keepAt, lt.ne', hit]),
            List.cons_append]
          exact moved.trans List.perm_middle
        · rw [List.filter_cons_of_neg (show keepAt t i a ≠ true by simp [keepAt, hit])]
          simpa [bin, hit] using moved

theorem min_perm {us vs : List Nat} (h : us.Perm vs) : us.min? = vs.min? := by
  cases ha : us.min? with
  | none =>
    rw [List.min?_eq_none_iff.mp ha] at h
    rw [h.symm.eq_nil]; rfl
  | some a =>
    obtain ⟨mem, first⟩ := List.min?_eq_some_iff.mp ha
    exact (List.min?_eq_some_iff.mpr ⟨h.subset mem, fun x hx => first _ (h.symm.subset hx)⟩).symm

private theorem cache_of_bins {c : Store H M} {b t : Nat}
    (obs : Buffers c m r out b t) (bins : ∀ i, (buffer m out i).Perm (bin xs i)) :
    Placed m out xs := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simpa only [buffer, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] using bins i
  · intro i
    rw [obs.mask]
    constructor
    · intro mem
      obtain ⟨a, tail, eq⟩ := List.exists_cons_of_ne_nil mem
      have belongs := (bins i).subset (show a ∈ buffer m out i by simp [eq])
      exact List.mem_map_of_mem ((mem_bin ..).mp belongs)
    · intro mem empty
      obtain ⟨⟨j,a⟩, ha, rfl⟩ := List.mem_map.mp mem
      have yes := (bins j).symm.subset ((mem_bin xs j a).mpr ha)
      simp [empty] at yes
  · intro i
    rw [obs.minima, min_perm ((bins i).map (fun a => a.key.timeNs))]
    rfl

variable {c : Store H M} {b t : Nat}

/-- The physical partition suffices even with repeated keys and an
    arbitrary permutation of the drained bin. Distinct keys determine
    the exact heap order by Observes.determined. -/
theorem Buffers.refines (obs : Buffers c m r out b t) (placed : Placed m r xs)
    (valid : Shape (c.radix m r xs)) (low : lowest xs = some (b,t)) :
    ∃ ys, Placed m out ys ∧ Observes (c.radix m out ys) (pull (c.radix m r xs) b t) := by
  let q := c.radix m r xs
  let after := pull q b t
  have fl : after.floor = some t := by
    have floor : (scatter (reset q b t) (bin q.later b)).floor = (reset q b t).floor := by
      generalize reset q b t = init, bin q.later b = es
      induction es generalizing init with
      | nil => rfl
      | cons a es ih => exact (ih (init.put a)).trans (put_floor init a)
    exact floor
  have tm : after.timers = q.timers := pull_timers valid b t
  obtain ⟨heap, bins⟩ := scatter_bins (reset q b t) t rfl (bin xs b) (by
    intro a ha
    have mem := (mem_bin ..).mp ha
    exact ⟨(valid.future _ mem).2.1, (lowest_spec low).least _ mem⟩)
  have split : ∀ i, (buffer m out i).Perm (bin after.later i) := by
    intro i
    have cleared : (if i = b then [] else buffer m r i).Perm (bin (reset q b t).later i) := by
      change List.Perm _ (bin (otherBins xs b) i)
      rw [bin_clear]
      split
      · exact .refl _
      · exact placed.buffer_perm _
    exact (obs.bins i).trans
      ((((placed.buffer_perm b).filter _).append cleared).trans (bins i).symm)
  have same : (c.radix m out after.later).timers = after.timers := by
    rw [tm]
    simp [q, Store.radix, obs.timers]
  have order : (c.radix m out after.later).heap.Perm after.heap := by
    have perm := obs.heap.trans ((placed.buffer_perm b).filter _)
    have pm : after.heap.Perm ((bin xs b).filter (atTime t)) := by
      rw [show (reset q b t).heap = [] from rfl, List.append_nil] at heap
      exact heap
    exact perm.trans pm.symm
  have matchesFloor : (c.radix m out after.later).floor = after.floor := by
    rw [fl]
    exact congrArg some obs.floor
  refine ⟨after.later, cache_of_bins obs split, matchesFloor, order, obs.order,
    by rw [same], ?_, .refl _⟩
  rw [same, tm]
  exact valid.timers

theorem move_of_buffers {ops : Storage H M} (placed : Placed m r xs)
    (valid : Shape (c.radix m r xs))
    (move : ∀ (b : Usize) (t : U64), c.hs r.current = [] → lowest xs = some (b.val,t.val) →
      (c.radix m r xs).timers.head?.any (fun a => a.key.timeNs < t.val) ≠ true →
      ∃ out, fel.RadixFutureEvents.pull_next_bucket c.heap c.map ops r b t = ok out ∧ Buffers c m r out b.val t.val) :
    Move c m ops r xs := by
  intro b t empty low go
  obtain ⟨out, call, obs⟩ := move b t empty low go
  obtain ⟨ys, bins, eq⟩ := obs.refines placed valid low
  exact ⟨out, ys, call, bins, eq⟩

end FelProof.Live
