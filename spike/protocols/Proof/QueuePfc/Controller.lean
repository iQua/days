import Proof.QueuePfc.Frame

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image
open LeanGuard.Days.Semantics.Pfc

abbrev Sets := Aeneas.Std.Array (List U64) 8#usize

def selected (sets : Sets) (i : U8) (h : i.val < 8) : List U64 :=
  sets.val[i.val]'(bound _ i h)

def changed (sets : Sets) (i : U8) (h : i.val < 8) (owner : U64) (add : Bool) : Sets :=
  sets.set (slot i) (update (selected sets i h) owner add)

def reflects (sets : Sets) (mask : PauseMask) : Prop :=
  ∀ i h, mask.getD i.val [] = names (selected sets i h)

theorem selected_after (sets : Sets) (i : U8) (h : i.val < 8) (owner : U64)
    (add : Bool) (j : U8) (hj : j.val < 8) :
    selected (changed sets i h owner add) j hj =
      if i = j then update (selected sets i h) owner add else selected sets j hj := by
  simp only [selected, changed, Aeneas.Std.Array.set, Aeneas.Std.Array.from_val, slot_value,
    List.getElem_set, UScalar.eq_equiv]

theorem reflects_after (sets : Sets) (mask : PauseMask) (i : U8) (h : i.val < 8)
    (owner : U64) (add : Bool) (sorted : ordered (selected sets i h))
    (same : reflects sets mask) :
    reflects (changed sets i h owner add)
      (applyControl mask i.val owner.val (action (command add))) := by
  obtain ⟨updated, _, rest⟩ := controllers_refine mask i.val _ owner add sorted (same i h)
  intro j hj
  rw [selected_after]
  by_cases eq : i = j
  · subst j
    simpa using updated
  · rw [ite_eq_right eq, rest j.val (fun h => eq ((UScalar.eq_equiv _ _).mpr h.symm))]
    exact same _ _

private theorem read_sets (sets : Sets) (i : U8) :
    sets.index_usize (slot i) =
      if h : i.val < 8 then ok (selected sets i h) else fail .arrayOutOfBounds := by
  exact read_index sets i

private theorem write_sets (sets : Sets) (i : U8) (h : i.val < 8) (owner : U64) (add : Bool) :
    sets.update (slot i) (update (selected sets i h) owner add) =
      ok (changed sets i h owner add) := by
  rw [write_index, ite_eq_left h]
  rfl

def blocked (sets : Sets) (i : U8) : Result Bool :=
  if h : i.val < 8 then ok (!(selected sets i h).isEmpty)
  else fail .arrayOutOfBounds

theorem host_paused_refines (s : HostPfcState) (i : U8) :
    s.is_paused (slot i) = blocked s.paused_by_controller i := by
  by_cases h : i.val < 8 <;>
    simp [HostPfcState.is_paused, read_sets, blocked, h,
      RustQueuePfc.alloc.collections.btree.set.BTreeSet.is_empty]

theorem switch_paused_refines (s : PfcQueueState) (i : U8) :
    s.is_paused (slot i) = blocked s.paused_by_controller i := by
  by_cases h : i.val < 8 <;>
    simp [PfcQueueState.is_paused, read_sets, blocked, h,
      RustQueuePfc.alloc.collections.btree.set.BTreeSet.is_empty]

/-- The controller mutation in scalar.rs:3389–3422, between selecting
    the PFC queue and testing whether a service decision can be scheduled.
    Calls to is_paused are extracted. Set updates use the iteration model. -/
def switchControl (s : PfcQueueState) (i : U8) (owner : U64) (add : Bool) :
    Result (PfcQueueState × Bool) := do
  let was ← s.is_paused (slot i)
  let xs ← s.paused_by_controller.index_usize (slot i)
  let sets ← s.paused_by_controller.update (slot i) (update xs owner add)
  let after := {s with paused_by_controller := sets}
  if add || !xs.contains owner then ok (after, false)
  else
    let paused ← after.is_paused (slot i)
    if paused then ok (after, false)
    else
      massert was
      ok (after, true)

/-- The corresponding host update at scalar.rs:3838–3868, before any
    newly eligible parked queue pairs are restarted. -/
def hostControl (s : HostPfcState) (i : U8) (owner : U64) (add : Bool) :
    Result (HostPfcState × Bool) := do
  let xs ← s.paused_by_controller.index_usize (slot i)
  let sets ← s.paused_by_controller.update (slot i) (update xs owner add)
  let after := {s with paused_by_controller := sets}
  if add || !xs.contains owner then ok (after, false)
  else
    let paused ← after.is_paused (slot i)
    ok (after, !paused)

theorem switch_control_refines (s : PfcQueueState) (i : U8) (owner : U64) (add : Bool) :
    switchControl s i owner add =
      if h : i.val < 8 then
        ok ({s with paused_by_controller := changed s.paused_by_controller i h owner add},
          resumed (selected s.paused_by_controller i h) owner add)
      else fail .arrayOutOfBounds := by
  by_cases h : i.val < 8
  · simp only [switchControl, switch_paused_refines, blocked, read_sets, dite_eq_left h, bind_ok,
      write_sets, selected_after, ite_true]
    generalize selected s.paused_by_controller i h = xs
    cases add with
    | true => simp [resumed]
    | false =>
      by_cases present : owner ∈ xs
      · have nonempty : xs.isEmpty = false := by
          cases xs <;> simp_all
        cases empty : (update xs owner false).isEmpty <;>
          simp only [resumed, List.contains_iff_mem.mpr present, empty, nonempty,
            massert, Bool.not_false, ite_true, bind_ok] <;> rfl
      · simp [resumed, present]
  · simp [switchControl, switch_paused_refines, blocked, h]

theorem host_control_refines (s : HostPfcState) (i : U8) (owner : U64) (add : Bool) :
    hostControl s i owner add =
      if h : i.val < 8 then
        ok ({s with paused_by_controller := changed s.paused_by_controller i h owner add},
          resumed (selected s.paused_by_controller i h) owner add)
      else fail .arrayOutOfBounds := by
  by_cases h : i.val < 8
  · simp only [hostControl, host_paused_refines, blocked, read_sets, dite_eq_left h, bind_ok,
      write_sets, selected_after, ite_true]
    generalize selected s.paused_by_controller i h = xs
    cases add <;> by_cases present : owner ∈ xs <;> simp [resumed, present]
  · simp [hostControl, read_sets, h]

theorem switch_eligibility (s : PfcQueueState) (mask : PauseMask) (same : reflects s.paused_by_controller mask)
    (i : U8) (h : i.val < 8) :
    s.is_paused (slot i) = ok (!eligible mask i.val) := by
  simp [switch_paused_refines, blocked, h, eligible, same i h, names]

theorem host_eligibility (s : HostPfcState) (mask : PauseMask) (same : reflects s.paused_by_controller mask)
    (i : U8) (h : i.val < 8) :
    s.is_paused (slot i) = ok (!eligible mask i.val) := by
  simp [host_paused_refines, blocked, h, eligible, same i h, names]

end QueuePfcProof
