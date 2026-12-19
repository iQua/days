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
    (incoming : U64) (i : Usize) (pos : i.val ≤ xs.length) :
    ∃ k, sp.scan_loop read node t incoming part ctx i = ok (.Ok k) ∧
      k.val = i.val + (xs.drop i.val).findIdx (fun x => decide (level t x < incoming.val)) := by
  have len : part.val.length = xs.length := by simp [same, ids]
  rw [sp.scan_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, len]
  split
  case isFalse done =>
    have eq : i.val = xs.length := by omega
    exact ⟨i, rfl, by simp [eq]⟩
  case isTrue inside =>
    have ix : part.val[i.val]? = some xs[i.val].2.id := by
      simp only [same, ids, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some]
    obtain ⟨c, v, call, get, _, _, eq⟩ := classify valid xs[i.val].2.flow
    change v.val = level t xs[i.val] at eq
    have flow := lookup _ (List.getElem_mem inside)
    have getId : Slice.index_usize part i = ok xs[i.val].2.id := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, ix]
    simp only [getId, bind_ok, flow,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, call, get, eq]
    split
    · rename_i lower
      refine ⟨i, rfl, ?_⟩
      rw [List.drop_eq_getElem_cons inside, List.findIdx_cons]
      simp [lower]
    · rename_i ahead
      have fit := part.length_ineq
      obtain ⟨j, add, succ⟩ :=
        Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at succ
      obtain ⟨k, run, whereAt⟩ := scan_from node valid part same lookup incoming j (by omega)
      refine ⟨k, by simpa [add] using run, ?_⟩
      rw [whereAt, succ, List.drop_eq_getElem_cons inside]
      simp [List.findIdx_cons, ahead, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
termination_by xs.length - i.val
decreasing_by omega

private theorem scan_refines (node : NodeId) (valid : t.val ≠ [])
    (part : Slice PayloadId) (same : part.val = ids xs)
    (lookup : ∀ x ∈ xs, read.call ctx x.2.id = ok (some x.2.flow)) (incoming : U64) :
    ∃ k, sp.scan read node t incoming part ctx = ok (.Ok k) ∧
      k.val = xs.findIdx (fun x => decide (level t x < incoming.val)) := by
  simpa [sp.scan] using scan_from node valid part same lookup incoming 0#usize (Nat.zero_le _)

/-- Actual return on a nonempty table, even before imposing the checkpoint
order invariant. In particular there is no addition overflow at a wrap. -/
theorem rank_scan (node : NodeId) (valid : t.val ≠ []) (rows : Rows read ctx left right xs)
    (p : Entry) :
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
  have both := rows.lookup
  rw [← pieces, List.forall_mem_append] at both
  obtain ⟨a, first, apos⟩ := scan_refines node valid left l both.1 v
  rw [eq] at apos
  simp only [sp.rank, call, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, get, first, UScalar.lt_equiv,
    Slice.len_val, Slice.length, len]
  rw [← pieces, List.findIdx_append, ← apos]
  split
  case isTrue => exact ⟨a, rfl, rfl⟩
  case isFalse last =>
    obtain ⟨b, second, bpos⟩ := scan_refines node valid right r both.2 v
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
  obtain ⟨k, call, eq⟩ := rank_scan node valid rows p
  have whereAt := eq.trans (rep.1.insert p).1
  refine ⟨k, call, whereAt, by rw [whereAt]; exact SpSpec.rank_le _ _ _, ?_⟩
  intro line rate time
  simp only [LeanGuard.Days.Scheduler.State.enqueue, List.findIdx_map, eq]
  rfl

end SpProof
