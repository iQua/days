import Proof.Bisect
import Proof.Sp.Class
import LeanGuard.Days.Scheduler

/-! The lookup contract is a raw read of a queued descriptor's flow ID.
It supplies neither a class nor an ordering decision. The two slices can
split the queue at any boundary, including inside a tie. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar

abbrev Lookup (T : Type) := core.ops.function.Fn T PayloadId (Option FlowId)

variable {T : Type} {read : Lookup T} {ctx : T} {xs history : List Entry}
  {left right : Slice PayloadId} {t : Slice U64}

structure Rows (read : Lookup T) (ctx : T) (left right : Slice PayloadId)
    (xs : List Entry) : Prop where
  pieces : left.val ++ right.val = ids xs
  fits : xs.length ≤ Usize.max
  lookup : ∀ x ∈ xs, read.call ctx x.2.id = ok (some x.2.flow)

private theorem scan_from (node : NodeId) (valid : t.val ≠ [])
    (part : Slice PayloadId) (same : part.val = ids xs)
    (lookup : ∀ x ∈ xs, read.call ctx x.2.id = ok (some x.2.flow))
    (incoming : U64) (sorted : SpSpec.Ordered (level t) xs) (lo hi : Usize)
    (after : lo.val ≤ xs.findIdx (fun x => decide (level t x < incoming.val)))
    (before : xs.findIdx (fun x => decide (level t x < incoming.val)) ≤ hi.val)
    (fits : hi.val ≤ xs.length) :
    ∃ k, sp.scan_loop read node t incoming part ctx lo hi = ok (.Ok k) ∧
      k.val = xs.findIdx (fun x => decide (level t x < incoming.val)) := by
  rw [sp.scan_loop.eq_def]
  simp only [UScalar.lt_equiv]
  split
  case isFalse done => exact ⟨lo, rfl, by omega⟩
  case isTrue more =>
    obtain ⟨d, half, mid, next, sub, div, add, inc, low, high, succ⟩ := Protocols.midpoint more
    have inside : mid.val < xs.length := by omega
    have ix : part.val[mid.val]? = some xs[mid.val].2.id := by
      simp only [same, ids, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some]
    obtain ⟨c, v, call, get, _, _, eq⟩ := classify valid xs[mid.val].2.flow
    change v.val = level t xs[mid.val] at eq
    have flow := lookup _ (List.getElem_mem inside)
    have getId : Slice.index_usize part mid = ok xs[mid.val].2.id := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, ix]
    have side := Protocols.probe (p := fun x => decide (level t x < incoming.val))
      (sorted.imp fun le => by simpa using Nat.lt_of_le_of_lt le) inside
    simp only [decide_eq_true_eq] at side
    simp only [sub, div, add, getId, bind_ok, flow,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, call, get, eq]
    split
    · rename_i lower
      rw [ite_eq_left lower] at side
      exact scan_from node valid part same lookup incoming sorted lo mid after side (by omega)
    · rename_i ahead
      rw [ite_eq_right ahead] at side
      simp only [inc, bind_ok]
      exact scan_from node valid part same lookup incoming sorted next hi (by omega) before fits
termination_by hi.val - lo.val
decreasing_by all_goals omega

private theorem scan_refines (node : NodeId) (valid : t.val ≠ [])
    (part : Slice PayloadId) (same : part.val = ids xs)
    (lookup : ∀ x ∈ xs, read.call ctx x.2.id = ok (some x.2.flow)) (incoming : U64)
    (sorted : SpSpec.Ordered (level t) xs) :
    ∃ k, sp.scan read node t incoming part ctx = ok (.Ok k) ∧
      k.val = xs.findIdx (fun x => decide (level t x < incoming.val)) := by
  have len : part.len.val = xs.length := by simp [Slice.len_val, Slice.length, same, ids]
  exact scan_from node valid part same lookup incoming sorted 0#usize part.len (Nat.zero_le _)
    (len ▸ List.findIdx_le_length) len.le

/-- Actual return on a nonempty table and a queue in descending service
order, before any history is named. The bisection needs the order. In
particular there is no addition overflow at a wrap. -/
theorem rank_scan (node : NodeId) (valid : t.val ≠ []) (rows : Rows read ctx left right xs)
    (sorted : SpSpec.Ordered (level t) xs) (p : Entry) :
    ∃ k, sp.rank read node t p.2.flow left right ctx = ok (.Ok k) ∧
      k.val = xs.findIdx (fun x => decide (level t x < level t p)) := by
  obtain ⟨c, v, call, get, _, _, eq⟩ := classify valid p.2.flow
  change v.val = level t p at eq
  let ys := xs.take left.val.length
  let zs := xs.drop left.val.length
  have pieces : ys ++ zs = xs := List.take_append_drop _ _
  have raw := rows.pieces
  unfold ids at raw
  have l : left.val = ids ys := by
    simp only [ys, ids, List.map_take]
    rw [← raw, List.take_left]
  have r : right.val = ids zs := by
    simp only [zs, ids, List.map_drop]
    rw [← raw, List.drop_left]
  have len : left.val.length = ys.length := by simpa [ids] using congrArg List.length l
  have order := List.pairwise_append.mp (pieces.symm ▸ sorted : SpSpec.Ordered (level t) (ys ++ zs))
  have both := rows.lookup
  rw [← pieces, List.forall_mem_append] at both
  obtain ⟨a, first, apos⟩ := scan_refines node valid left l both.1 v order.1
  rw [eq] at apos
  simp only [sp.rank, call, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, get, first, UScalar.lt_equiv,
    Slice.len_val, Slice.length, len]
  rw [← pieces, List.findIdx_append, ← apos]
  split
  case isTrue => exact ⟨a, rfl, rfl⟩
  case isFalse last =>
    obtain ⟨b, second, bpos⟩ := scan_refines node valid right r both.2 v order.2.1
    rw [eq] at bpos
    have full := rows.fits
    rw [← pieces, List.length_append] at full
    have ae : a.val ≤ ys.length := apos ▸ List.findIdx_le_length
    have be : b.val ≤ zs.length := bpos ▸ List.findIdx_le_length
    obtain ⟨k, add, sum⟩ := Protocols.success (Usize.add_spec (x := a) (y := b) (by omega))
    refine ⟨k, ?_, ?_⟩
    · simp only [second, bind_ok, add]
    · rw [← bpos]; omega

theorem rank_empty (node : NodeId) (empty : t.val = []) (read : Lookup T) (ctx : T)
    (flow : FlowId) (left right : Slice PayloadId) :
    sp.rank read node t flow left right ctx = ok (.Err (.InvalidSchedulerState node)) := by
  simp only [sp.rank, empty_class empty, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

/-- The rank used for Q1's At placement is the number of residents in
the same or a higher band. LeanGuard's boundary replay returns the same
index with no change to the scheduler configuration. -/
theorem rank_refines (node : NodeId) (valid : t.val ≠ []) (rows : Rows read ctx left right xs)
    (rep : SpSpec.Represents (level t) xs history) (p : Entry) :
    ∃ k, sp.rank read node t p.2.flow left right ctx = ok (.Ok k) ∧
      k.val = SpSpec.rank (level t) xs p ∧ k.val ≤ xs.length ∧
      ∀ line rate time, (LeanGuard.Days.Scheduler.State.sp (table t)).enqueue line rate time
        (packet p.2) (xs.map fun x => packet x.2) = .ok (.sp (table t), k.val) := by
  obtain ⟨k, call, eq⟩ := rank_scan node valid rows rep.1 p
  have whereAt := eq.trans (rep.1.insert p).1
  refine ⟨k, call, whereAt, by rw [whereAt]; exact SpSpec.rank_le _ _ _, ?_⟩
  intro line rate time
  simp only [LeanGuard.Days.Scheduler.State.enqueue, List.findIdx_map, eq]
  rfl

end SpProof
