import Proof.Fel.Heads
import Proof.Fel.Observations
import Proof.Fel.Write

/-! # Reading the radix caches, deciding whether to pull, and peeking -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark)

abbrev Storage (H M : Type) := fel.RadixStorage (Radix H M)

/-- The library bit scan has its standard 64-bit meaning on nonzero words. -/
def BitScan (ops : Storage H M) : Prop :=
  ∀ word : U64, word ≠ 0#u64 → ∃ n, ops.trailing_zeros word = ok n ∧
    n.val = word.bv.ctz.toNat

/-- Only the buffer movement is external. The read of the occupancy
    word, the selected index and timestamp and the decision to call this
    operation are all proved separately. This contract is local to the
    actual state and is needed only when that state requires a pull. -/
def Move (ops : Storage H M) (r : Radix H M) (xs : Entries) : Prop :=
  ∀ (b : Usize) (t : U64), (c.hs r.current) = [] → lowest xs = some (b.val, t.val) →
    ((c.radix m r xs).timers.head?.any (fun a => a.key.timeNs < t.val)) ≠ true →
    ∃ out ys, ops.pull_next_bucket r b t = ok out ∧ Placed m out ys ∧
      Observes (c.radix m out ys) (pull (c.radix m r xs) b.val t.val)

def indexTime (x : Usize × U64) := (x.1.val, x.2.val)

variable (ops : Storage H M)

theorem next_bucket (scan : BitScan ops) (r : Radix H M) (xs : Entries)
    (good : Placed m r xs) (size : (c.hs r.current).length ≤ Usize.max) :
    ∃ o, fel.RadixFutureEvents.next_bucket c.heap c.map ops r = ok o ∧
      o.map indexTime = if (c.radix m r xs).heap = [] then lowest xs else none := by
  obtain ⟨n, get, len⟩ := c.size _ size
  have isEmpty : n = 0#usize ↔ (c.radix m r xs).heap = [] := by
    simp [Store.radix, UScalar.eq_equiv, len]
  by_cases zero : n = 0#usize
  · rw [ite_eq_left (isEmpty.mp zero), ← good.cached.read]
    by_cases nz : r.non_empty = 0#u64
    · refine ⟨none, ?_, ?_⟩
      · simp [fel.RadixFutureEvents.next_bucket, get, zero, nz]
      · simp [Cache.read, cache, nz]
    · have nonzero : (cache r).mask ≠ 0 := mt (UScalar.eq_equiv_bv_eq r.non_empty 0#u64).mpr nz
      obtain ⟨i, read, val⟩ := scan r.non_empty nz
      have bound := BitVec.lt_of_getLsbD (ctz_first (cache r).mask nonzero).1
      have small : i.val < 64 := by rw [val]; exact bound
      let b := UScalar.cast .Usize i
      have cast : b.val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i (by scalar_tac)
      have inRange : b.val < 64 := cast.trans_lt small
      have valid : b.val < r.bucket_min.val.length := by simpa using inRange
      obtain ⟨t, atBin, eq⟩ := Protocols.success
        (Array.index_usize_spec r.bucket_min b (by simpa using inRange))
      refine ⟨some (b,t), ?_, ?_⟩
      · dsimp [b] at atBin ⊢
        simp [fel.RadixFutureEvents.next_bucket, get, zero, nz, read, lift, atBin]
      · have time : (cache r).minimum b.val = t.val := by rw [minimum_at r b valid, eq]
        rw [Cache.read, ite_eq_right nonzero]
        change some (b.val, t.val) = some ((cache r).mask.ctz.toNat, _)
        rw [← time, show b.val = (cache r).mask.ctz.toNat from cast.trans val]
  · exact ⟨none, by simp [fel.RadixFutureEvents.next_bucket, get, zero],
      by rw [ite_eq_right (mt isEmpty.mpr zero)]; rfl⟩

/-- The part of pop_hot following a possible pull. -/
def finish (r : Radix H M) : Result (PopReply × Radix H M) := do
  let (reply, h, t) ← fel.pop_heads c.heap c.map r.current r.timers
  ok (reply, { r with current := h, timers := t })

theorem prepare_pop (scan : BitScan ops) (r : Radix H M) (xs : Entries)
    (good : Placed m r xs) (size : (c.hs r.current).length ≤ Usize.max)
    (shape : Shape (c.radix m r xs)) (move : Move c m ops r xs) :
    ∃ ready ys, Placed m ready ys ∧ Observes (c.radix m ready ys) (prepare (c.radix m r xs)) ∧
      fel.RadixFutureEvents.pop_hot c.heap c.map ops r = finish c ready := by
  obtain ⟨o, call, result⟩ := next_bucket c m ops scan r xs good size
  cases o with
  | none =>
    refine ⟨r, xs, good, ?_, ?_⟩
    · cases h : (c.radix m r xs).heap with
      | nil =>
        have l : lowest xs = none := by simpa [h] using result.symm
        simpa [prepare, h, show (c.radix m r xs).later = xs from rfl, l] using observes_self shape
      | cons => simpa [prepare, h] using observes_self shape
    · simp [fel.RadixFutureEvents.pop_hot, call, finish]
  | some pair =>
    obtain ⟨b,t⟩ := pair
    have empty : (c.radix m r xs).heap = [] := by
      by_contra ne
      simp [ne] at result
    have hh : c.hs r.current = [] := by simpa [Store.radix] using empty
    have low : lowest xs = some (b.val, t.val) := by simpa [empty, indexTime] using result.symm
    rw [prepare, empty, show (c.radix m r xs).later = xs from rfl, low]
    by_cases earlier : (c.radix m r xs).timers.head?.any (fun a => a.key.timeNs < t.val) = true
    · refine ⟨r, xs, good, ?_, ?_⟩
      · simpa [earlier] using observes_self shape
      · cases ht : c.ts r.timers with
        | nil => simp [Store.radix, ht] at earlier
        | cons a tail =>
          simp [Store.radix, ht, key] at earlier
          have lt : a.key.time_ns.val < t.val := of_decide_eq_true earlier
          simp [fel.RadixFutureEvents.pop_hot, call, c.firstMap, ht, UScalar.lt_equiv, lt, finish]
    · obtain ⟨ready, ys, pullCall, placed, layout⟩ := move b t hh low earlier
      refine ⟨ready, ys, placed, ?_, ?_⟩
      · simpa [earlier] using layout
      · cases ht : c.ts r.timers with
        | nil => simp [fel.RadixFutureEvents.pop_hot, call, c.firstMap, ht, pullCall, finish]
        | cons a tail =>
          simp [Store.radix, ht, key] at earlier
          have ge : ¬ a.key.time_ns.val < t.val := of_decide_eq_false earlier
          simp [fel.RadixFutureEvents.pop_hot, call, c.firstMap, ht, UScalar.lt_equiv, ge,
            pullCall, finish]

private theorem min_time (a b : Nat) : (if b < a then b else a) = min a b := by split <;> omega

theorem radix_peek (scan : BitScan ops) (r : Radix H M) (xs : Entries)
    (good : Placed m r xs) (shape : Shape (c.radix m r xs))
    (size : (c.hs r.current).length ≤ Usize.max) :
    ∃ t, fel.RadixFutureEvents.peek_min_time_ns c.heap c.map ops r = ok t ∧
      t.map (fun n => n.val) = peek (c.radix m r xs) := by
  obtain ⟨n, get, len⟩ := c.size _ size
  obtain ⟨o, call, result⟩ := next_bucket c m ops scan r xs good size
  have isEmpty : n = 0#usize ↔ (c.radix m r xs).heap = [] := by
    simp [Store.radix, UScalar.eq_equiv, len]
  have join (v : U64) (t : event.EventKey) :
      ∃ out : Option U64, (if t.time_ns < v then ok (some t.time_ns) else ok (some v)) =
        ok out ∧ out.map (fun n => n.val) = some (min v.val t.time_ns.val) := by
    rw [← min_time]
    by_cases lt : t.time_ns < v
    · exact ⟨_, by rw [ite_eq_left lt], by rw [ite_eq_left ((UScalar.lt_equiv ..).mp lt)]; rfl⟩
    · exact ⟨_, by rw [ite_eq_right lt], by rw [ite_eq_right (mt (UScalar.lt_equiv ..).mpr lt)]; rfl⟩
  unfold peek
  by_cases zero : n = 0#usize
  · have empty := isEmpty.mp zero
    rw [empty, show (c.radix m r xs).later = xs from rfl]
    rw [ite_eq_left empty] at result
    rw [← result]
    cases o with
    | none =>
      cases ht : c.ts r.timers <;>
        simp [fel.RadixFutureEvents.peek_min_time_ns, get, zero, call, core.option.Option.map,
          c.firstMap, ht, Store.radix, headTime, earlierTime, key]
    | some pair =>
      obtain ⟨b,v⟩ := pair
      cases ht : c.ts r.timers with
      | nil =>
        refine ⟨some v, ?_, ?_⟩
        · simp [fel.RadixFutureEvents.peek_min_time_ns, get, zero, call, core.option.Option.map,
            fel.RadixFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU64U64.call_once,
            c.firstMap, ht]
        · simp [indexTime, Store.radix, ht, headTime, earlierTime]
      | cons a tail =>
        obtain ⟨t, choose, time⟩ := join v a.key
        refine ⟨t, ?_, ?_⟩
        · simpa [fel.RadixFutureEvents.peek_min_time_ns, get, zero, call, core.option.Option.map,
            fel.RadixFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU64U64.call_once,
            c.firstMap, ht] using choose
        · simpa [indexTime, Store.radix, ht, headTime, earlierTime, key] using time
  · have nz : n.val ≠ 0 := by simpa [UScalar.eq_equiv] using zero
    rw [head_floor shape (t := r.last_time_ns.val) rfl (mt isEmpty.mpr zero)]
    cases ht : c.ts r.timers with
    | nil =>
      exact ⟨some r.last_time_ns, by simp [fel.RadixFutureEvents.peek_min_time_ns, get, nz,
        c.firstMap, ht], by simp [headTime, earlierTime, Store.radix, ht]⟩
    | cons a tail =>
      obtain ⟨t, choose, time⟩ := join r.last_time_ns a.key
      refine ⟨t, ?_, ?_⟩
      · simpa [fel.RadixFutureEvents.peek_min_time_ns, get, nz, c.firstMap, ht] using choose
      · simpa [Store.radix, ht, headTime, earlierTime, key] using time

end FelProof.Live
