import Proof.Pfc.PortState
import Proof.Pfc.Receive

/-! Ordered controller storage for both receivers. The collection supplies
ordered iteration, ordinary membership insertion and removal, and comparison
with a slice. No operation knows the meaning of the frame or its direction. -/

namespace PfcControl.Reception

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace
open LeanGuard.Days.Semantics

structure Ordered {S : Type} (ops : pfc.reception.Controllers S) (ids : S → List NodeId) : Prop where
  strict : ∀ s, ((ids s).map (·.val)).Pairwise (· < ·)
  count : ∀ s, ∃ n, ops.len s = ok n ∧ n.val = (ids s).length
  snapshot : ∀ s, ∃ v, ops.members s = ok v ∧ v.val = ids s
  insert : ∀ s id, (ids s).length < Usize.max → ∃ t, ops.insert s id = ok t ∧
    ∀ x, x ∈ ids t ↔ x = id ∨ x ∈ ids s
  remove : ∀ s id, ∃ t, ops.remove s id = ok t ∧ ∀ x, x ∈ ids t ↔ x ≠ id ∧ x ∈ ids s
  compare : ∀ s (xs : Slice NodeId), ids s = xs.val → ops.«matches» s xs = ok true

def Holds {S : Type} (ids : S → List NodeId) (sets : Sets S) (m : Pfc.PauseMask) : Prop :=
  ∀ i : Nat, i < 8 → ∃ s, sets.val[i]? = some s ∧ (ids s).map (·.val) = m.getD i []

structure Control (parent : Event) (header : PfcHeader) (f : Frame) : Prop where
  frame : EventProof.wire parent false = f.event
  link : header.controlled_link.val = f.header.controlledLink
  priority : header.priority.val = f.header.priority
  action : header.pause = f.header.pause
  bound : f.header.priority < 8

structure State {S : Type} (ids : S → List NodeId) (sets : Sets S)
    (service : Option PayloadId) (ready : Bool) (cursor : U64) (p : Port) : Prop where
  mask : Holds ids sets p.mask
  busy : service.map (·.val) = p.busy
  pending : ready = p.ready
  sequence : cursor.val = p.cursor

variable {S : Type} {ops : pfc.reception.Controllers S} {ids : S → List NodeId}
  {sets : Sets S} {m : Pfc.PauseMask} {service : Option PayloadId} {ready : Bool} {cursor : U64}
  {parent : Event} {header : PfcHeader} {p : Port} {f : Frame}
  {r : PfcControlTransitionRecord}

theorem Holds.counts (h : Holds ids sets m) (lib : Ordered ops ids) : Counts ops sets m := by
  intro i hi
  obtain ⟨s, slot, eq⟩ := h i hi
  obtain ⟨n, run, count⟩ := lib.count s
  exact ⟨s, n, slot, run, by simp [← eq, count]⟩

theorem Holds.strict (h : Holds ids sets m) (lib : Ordered ops ids) (i : Nat) (hi : i < 8) :
    (m.getD i []).Pairwise (· < ·) := by
  obtain ⟨s, _, eq⟩ := h i hi
  rw [← eq]
  exact lib.strict s

theorem Control.slot (h : Control parent header f) :
    (core.convert.num.FromUsizeU8.from header.priority).val = f.header.priority :=
  (core.convert.num.FromUsizeU8.from_val_eq _).trans h.priority

/-- The selected row, all eight service gates and the port fields are read
from one owner. The queue number is zero on an admitted egress. -/
theorem snapshot_refines (lib : Ordered ops ids) (frame : Control parent header f)
    (state : State ids sets service ready cursor p)
    (room : (p.mask.getD f.header.priority []).length < Usize.max) :
    ∃ port, pfc.reception.snapshot ops 0#u64 sets
      (core.convert.num.FromUsizeU8.from header.priority) service ready cursor = ok port ∧
      Switch.Input port parent header p f := by
  obtain ⟨s, slot, eq⟩ := state.mask _ frame.bound
  obtain ⟨v, members, row⟩ := lib.snapshot s
  obtain ⟨bits, run, gates⟩ := mask_refines (state.mask.counts lib)
  refine ⟨⟨0#u64, v, bits, service, ready, cursor⟩, ?_, frame.frame, frame.link, frame.priority,
    frame.action, frame.bound, rfl, ?_, state.mask.strict lib _ frame.bound, ?_, gates,
    state.busy, state.pending, state.sequence⟩
  · simp only [pfc.reception.snapshot, Array.index_usize, Array.getElem?_Usize_eq, frame.slot,
      slot, bind_ok, members, run]
  · exact row ▸ eq
  · exact Switch.Room.small (by simpa only [← eq, List.length_map, ← row] using room)

private theorem same_ids {xs ys : List NodeId}
    (eq : xs.map (·.val) = ys.map (·.val)) : xs = ys :=
  List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) eq

/-- The collection's comparison assertion follows from membership and
ordering. It is independent of whether this was a duplicate assignment. -/
private theorem edit (lib : Ordered ops ids) {s : S}
    (before : ids s = r.before_controllers.val)
    (row : Switch.RecordView r (step .switch p f).record)
    (strict : (p.mask.getD f.header.priority []).Pairwise (· < ·))
    (room : (ids s).length < Usize.max) :
    ∃ t, pfc.commit ops s r = ok (f.header.pause, t) ∧ ids t = r.after_controllers.val := by
  have members := row.controller_edit strict
  have sorted : (r.after_controllers.val.map (·.val)).Pairwise (· < ·) := by
    rw [row.after]
    exact step_strict .switch p f _ strict
  have complete (t : S) (h : ∀ x, x ∈ ids t ↔ x ∈ r.after_controllers.val) :
      ids t = r.after_controllers.val ∧ ops.«matches» t r.after_controllers.deref = ok true := by
    have sorted' := List.pairwise_map.mp (lib.strict t)
    have sorted'' := List.pairwise_map.mp sorted
    have perm := (List.perm_ext_iff_of_nodup
      (sorted'.imp (fun lt eq => Nat.ne_of_lt lt (congrArg UScalar.val eq)))
      (sorted''.imp (fun lt eq => Nat.ne_of_lt lt (congrArg UScalar.val eq)))).mpr h
    have eq := List.Perm.eq_of_pairwise' sorted' sorted'' perm
    exact ⟨eq, lib.compare _ _ (by simpa [alloc.vec.Vec.deref] using eq)⟩
  cases action : f.header.pause with
  | false =>
    have which : r.action = .Resume := by simp [row.action, step, action]
    obtain ⟨t, run, mem⟩ := lib.remove s r.controller
    obtain ⟨out, check⟩ := complete t (by
      intro x
      rw [mem, members, which, before]
      by_cases h : x = r.controller <;> simp [h])
    exact ⟨t, by simp [pfc.commit, which, run, check], out⟩
  | true =>
    have which : r.action = .Pause := by simp [row.action, step, action]
    obtain ⟨t, run, mem⟩ := lib.insert s r.controller room
    obtain ⟨out, check⟩ := complete t (by
      intro x
      rw [mem, members, which, before]
      by_cases h : x = r.controller <;> simp [h])
    exact ⟨t, by simp [pfc.commit, which, run, check], out⟩

/-- The write changes only the selected persistent set. Re-reading the
sets now yields exactly the service mask in the controller specification. -/
theorem commit_refines (lib : Ordered ops ids) (original : Holds ids sets p.mask)
    (row : Switch.RecordView r (step .switch p f).record)
    (bound : f.header.priority < 8) (room : (p.mask.getD f.header.priority []).length < Usize.max) :
    let i := core.convert.num.FromUsizeU8.from r.priority
    ∃ s t, sets.val[i.val]? = some s ∧ pfc.commit ops s r = ok (f.header.pause, t) ∧
      ids t = r.after_controllers.val ∧ Holds ids (sets.set i t) (f.maskAfter p.mask) := by
  let i := core.convert.num.FromUsizeU8.from r.priority
  have at_i : i.val = f.header.priority :=
    (core.convert.num.FromUsizeU8.from_val_eq _).trans row.priority
  obtain ⟨s, slot, eq⟩ := original _ bound
  have before : ids s = r.before_controllers.val := same_ids (eq.trans row.before.symm)
  obtain ⟨t, run, after⟩ := edit lib before row (original.strict lib _ bound)
    (by simpa only [← eq, List.length_map] using room)
  refine ⟨s, t, ?_, run, after, ?_⟩
  · change sets.val[i.val]? = some s
    rw [at_i, slot]
  · intro j hj
    change ∃ x, (sets.set i t).val[j]? = some x ∧ _
    rw [Array.set_val_eq, at_i]
    by_cases same : j = f.header.priority
    · subst j
      exact ⟨t, List.getElem?_set_self (by simpa using bound), by rw [after]; exact row.after⟩
    · rw [List.getElem?_set_ne (Ne.symm same)]
      have other : (f.maskAfter p.mask).getD j [] = p.mask.getD j [] :=
        step_other_priority .switch p f same
      rw [other]
      exact original j hj

end PfcControl.Reception
