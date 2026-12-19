import Proof.Wfq.Frontier
import Proof.Queue.Arrival
import Proof.Pfc.HostRoleQueue

/-! Search a wrapped deque in physical order. A tie never displaces an
older arrival. The same table supplies every comparison and the write. -/

namespace WfqProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar

variable {A T D : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}
  {t : T} {f : Q} {q : D} {read : pfc.host.Queue D} {write : queue.Waiting D}
  {values : D → List PayloadId}

private theorem from_position (ex : Exact a) (map : Table table get) (good : Good f)
    (node : NodeId) (block : Slice PayloadId) (all : ∀ id ∈ block.val, Bound get t id.val)
    (i : Usize) :
    ∃ j, wfq.rank_loop a table t block f node i = ok (.Ok j) ∧
      j.val = i.val + WfqSpec.rank (tags get t)
        ((block.val.drop i.val).map UScalar.val) (rat f) := by
  rw [wfq.rank_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i h
    exact ⟨i, rfl, by simp [List.drop_eq_nil_of_le (le_of_not_gt h), WfqSpec.rank]⟩
  case isTrue =>
    rename_i h
    obtain ⟨x, entry, gx, tag⟩ := (all _ (List.getElem_mem h)).tag
    simp only [read_slice (List.getElem?_eq_getElem h), bind_ok, map.read, entry,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    rw [ex.less good gx]
    simp only [bind_ok, decide_eq_true_eq, WfqSpec.rank, List.drop_eq_getElem_cons h, List.map_cons,
      List.findIdx_cons, tag]
    by_cases smaller : rat f < rat x
    · exact ⟨i, by simp [smaller], by simp [smaller]⟩
    · obtain ⟨p, add, inc⟩ := increment h
      obtain ⟨j, run, eq⟩ := from_position ex map good node block all p
      rw [inc] at eq
      refine ⟨j, by simpa [smaller, add] using run, ?_⟩
      simp only [WfqSpec.rank] at eq
      simp only [smaller, ite_false]
      omega
termination_by block.val.length - i.val
decreasing_by omega

theorem rank_refines (ex : Exact a) (map : Table table get) (good : Good f)
    (node : NodeId) (block : Slice PayloadId) (all : ∀ id ∈ block.val, Bound get t id.val) :
    ∃ j, wfq.rank a table t block f node = ok (.Ok j) ∧
      j.val = WfqSpec.rank (tags get t) (block.val.map UScalar.val) (rat f) ∧
      j.val ≤ block.val.length := by
  obtain ⟨j, run, eq⟩ := from_position ex map good node block all 0#usize
  simp only [show (0#usize).val = 0 by rfl, List.drop_zero, Nat.zero_add] at eq
  refine ⟨j, run, eq, ?_⟩
  rw [eq, ← List.length_map (f := UScalar.val) («as» := block.val)]
  exact List.findIdx_le_length

def Inserted (get : Lookup T) (t t' : T) (id : PayloadId) (f : Q) : Prop :=
  ∀ i, get t' i = if i = id.val then some f else get t i

theorem Inserted.tags_eq {t' : T} {id : PayloadId} (change : Inserted get t t' id f) :
    tags get t' = WfqSpec.put (tags get t) id.val (some (rat f)) := by
  funext i
  unfold tags WfqSpec.put
  rw [change]
  split <;> rfl

theorem place_refines (ex : Exact a) (map : Table table get) (good : Good f)
    (node : NodeId) (id : PayloadId) (fresh : get t id.val = none)
    (line : QueueRole.Line write values) (deque : PfcControl.HostRole.Deque read values q)
    (all : ∀ p ∈ values q, Bound get t p.val) :
    ∃ t' q', wfq.place a table read write t q id f node = ok (.Ok (), t', q') ∧
      Inserted get t t' id f ∧ values q' =
        (values q).insertIdx (WfqSpec.rank (tags get t) ((values q).map UScalar.val) (rat f)) id := by
  obtain ⟨left, right, slices, eq⟩ := deque.slices
  rw [← eq] at all
  obtain ⟨i, first, hi, bi⟩ := rank_refines ex map good node left
    (fun p h => all p (List.mem_append_left _ h))
  obtain ⟨t', store, change⟩ := map.store t id f
  rw [fresh] at store
  have fits := deque.fits
  rw [← eq, List.length_append] at fits
  have pos : WfqSpec.rank (tags get t) ((values q).map UScalar.val) (rat f) =
      if i.val < left.val.length then i.val else
        WfqSpec.rank (tags get t) (right.val.map UScalar.val) (rat f) + left.val.length := by
    rw [← eq, List.map_append, hi]
    simp only [WfqSpec.rank, List.findIdx_append, List.length_map]
    rfl
  simp only [wfq.place, slices, bind_ok, uncurry, first,
    core.result.Result.Insts.CoreOpsTry.branch, pos]
  by_cases exhausted : i = left.len
  · have ended : i.val = left.val.length := by rw [exhausted, Slice.len_val, Slice.length]
    obtain ⟨j, second, hj, bj⟩ := rank_refines ex map good node right
      (fun p h => all p (List.mem_append_right _ h))
    obtain ⟨k, add, hv⟩ := Protocols.success (Usize.add_spec (x := i) (y := j) (by omega))
    obtain ⟨q', put, placed⟩ := line.put q k id (by rw [← eq, List.length_append]; omega)
    refine ⟨t', q', ?_, change, ?_⟩
    · simp only [ite_eq_left exhausted, second, bind_ok,
        add, store, uncurry, core.option.Option.is_some, put]
      rfl
    · rw [placed, hv, hj, ended, Nat.add_comm]
      simp
  · have before : i.val < left.val.length := by
      rw [UScalar.eq_equiv, Slice.len_val, Slice.length] at exhausted
      omega
    obtain ⟨q', put, placed⟩ := line.put q i id (by rw [← eq, List.length_append]; omega)
    refine ⟨t', q', ?_, change, by simpa [before] using placed⟩
    simp only [ite_eq_right exhausted, store, bind_ok, uncurry, core.option.Option.is_some, put]
    rfl

end WfqProof
