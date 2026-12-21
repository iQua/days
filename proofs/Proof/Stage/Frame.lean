import Proof.Stage.Feed
import Proof.Stage.Order
import Proof.Stage.Record

/-! Capture the slice write-backs made by the activation path. The ordered
cause index enumerates push positions. Looking through holes is different
from removing all entries for a flow. -/
namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.scalar
open RustTime.mechanism_trace

abbrev Slots := Slice (Option CollectiveStage)
abbrev Cause := PendingCollectiveProgress
abbrev Pending := Slice (Option Cause)
abbrev Records := alloc.vec.Vec MechanismTransitionRecord

def view (slots : Slots) : Stages := fun j => slots.val[j]?.join
def pending (slots : Pending) : List Cause := slots.val.filterMap id

private theorem spent {α : Type} {xs : List (Option α)} {i : Nat} {x : α}
    (atSlot : xs[i]? = some (some x)) :
    StageSpec.Spent x (xs.filterMap id) ((xs.set i none).filterMap id) := by
  induction xs generalizing i with
  | nil => simp at atSlot
  | cons y ys ih =>
    cases i with
    | zero =>
      have eq : y = some x := Option.some.inj atSlot
      subst y
      exact ⟨[], _, rfl, rfl⟩
    | succ i =>
      obtain ⟨l, r, a, b⟩ := ih (i := i) atSlot
      cases y with
      | none => exact ⟨l, r, a, b⟩
      | some v => exact ⟨v :: l, r, congrArg (v :: ·) a, congrArg (v :: ·) b⟩

/-- The generator subroutine borrows only its own slot. This covers arbitrary
generator writes, including the TCP plan, timer cursor and RoCE start. -/
theorem generator_frame (table : Table) (i : Usize) (inRange : i.val < table.val.length) :
    ∃ g put, stage_index.slot_mut table i = ok (g, put) ∧ table.val[i.val]? = some g ∧
      ∀ updated, (put updated).val[i.val]? = some updated ∧
        ∀ j, j ≠ i.val → (put updated).val[j]? = table.val[j]? := by
  obtain ⟨⟨g, put⟩, read, rfl, rfl⟩ := success (Slice.index_mut_usize_spec table i inRange)
  refine ⟨_, _, read, List.getElem?_eq_getElem inRange, fun updated => ?_⟩
  simp only [Slice.set_val_eq]
  exact ⟨List.getElem?_set_self inRange, fun j ne => List.getElem?_set_ne (Ne.symm ne)⟩

/-- Preserve the raw option at every other position. An empty slot
remains in range even though a lookup would also return none past the end. -/
theorem mark_active (slots : Slots) (i : Usize) (s : CollectiveStage)
    (read : view slots i.val = some s) :
    ∃ after, stage_index.mark_active slots i = ok (some { s with activated := true }, after) ∧
      view after i.val = some { s with activated := true } ∧
      ∀ j, j ≠ i.val → after.val[j]? = slots.val[j]? := by
  have atSlot : slots.val[i.val]? = some (some s) := by
    unfold view at read
    cases h : slots.val[i.val]? with
    | none => simp [h] at read
    | some x => simp [h] at read; rw [read]
  obtain ⟨bound, val⟩ := List.getElem?_eq_some_iff.mp atSlot
  obtain ⟨⟨_, _⟩, get, rfl, rfl⟩ := success (Slice.index_mut_usize_spec slots i bound)
  simp only [stage_index.mark_active, get, bind_ok, uncurry, val]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [view, Slice.set_val_eq, bound]
  · intro j ne
    simp [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm ne)]

theorem append_progress (rows : Records) (r : CollectiveProgressRecord)
    (space : rows.val.length < Usize.max) :
    ∃ after, stage.append_progress rows (some r) = ok (some (), after) ∧
      after.val = rows.val ++ [.Collective r] := by
  obtain ⟨after, push, val⟩ := success (alloc.vec.Vec.push_spec rows (.Collective r) space)
  exact ⟨after, by simp only [stage.append_progress, push, bind_ok], val⟩

theorem missing_progress (rows : Records) : stage.append_progress rows none = ok (none, rows) :=
  rfl

abbrev CauseKey := U64 × Usize

/-- Each entry of the sorted suffix points either to its original flow
or to a hole left by an earlier release. -/
def IndexedCause (slots : Pending) (k : CauseKey) : Prop :=
  k.2.val < slots.val.length ∧
    ∀ c, slots.val[k.2.val]? = some (some c) → c.flow = k.1

def firstCause (slots : Pending) (flow : U64) : List CauseKey → Option (Usize × Cause)
  | [] => none
  | (k, i) :: rest =>
    if k = flow then
      match slots.val[i.val]?.join with
      | some c => some (i, c)
      | none => firstCause slots flow rest
    else none

def Claimed (slots : Pending) (flow : U64) (xs : List CauseKey) (after : Pending) :
    Option Cause → Prop
  | none => firstCause slots flow xs = none ∧ after = slots
  | some c => (∃ i, firstCause slots flow xs = some (i, c) ∧ after = slots.set i none) ∧
      c.flow = flow ∧ StageSpec.Spent c (pending slots) (pending after)

private theorem different (x y : U64) :
    core.cmp.PartialEq.ne.trait_default event.FlowId.Insts.CoreCmpPartialEqFlowId x y =
      ok (decide (x ≠ y)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    event.FlowId.Insts.CoreCmpPartialEqFlowId.eq, UScalar.eq_equiv]

private theorem take_loop {S : Type} (read : Feed S CauseKey) (slots : Pending) (flow : U64)
    (s : S) (xs : List CauseKey) (n : Usize) (feed : Reads read s xs)
    (index : ∀ k ∈ xs, IndexedCause slots k) (room : n.val + xs.length ≤ Usize.max) :
    ∃ o examined after, stage.take_loop read slots flow s n = ok (o, examined, after) ∧
      Claimed slots flow xs after o := by
  induction xs generalizing s n with
  | nil =>
    obtain ⟨t, done⟩ := feed
    rw [stage.take_loop.eq_def]
    simp only [done, bind_ok, uncurry]
    exact ⟨none, n, slots, rfl, rfl, rfl⟩
  | cons k xs ih =>
    rcases k with ⟨key, i⟩
    obtain ⟨t, step, rest⟩ := feed
    obtain ⟨⟨bound, indexed⟩, valid⟩ := List.forall_mem_cons.mp index
    rw [stage.take_loop.eq_def]
    simp only [step, bind_ok, uncurry, different, decide_eq_true_eq]
    by_cases eq : key = flow
    case neg =>
      rw [ite_eq_left eq]
      exact ⟨none, n, slots, rfl, by simp [Claimed, firstCause, eq]⟩
    subst key
    change i.val < slots.val.length at bound
    obtain ⟨⟨_, _⟩, get, rfl, rfl⟩ := success (Slice.index_mut_usize_spec slots i bound)
    simp only [ne_eq, not_true_eq_false, ite_false, get, bind_ok, uncurry, core.option.Option.take]
    cases entry : slots.val[i.val] with
    | some c =>
      have hit : slots.val[i.val]? = some (some c) := by rw [List.getElem?_eq_getElem bound, entry]
      refine ⟨some c, n, slots.set i none, rfl, ⟨i, ?_, rfl⟩, indexed c hit, ?_⟩
      · simp [firstCause, hit]
      · simpa only [pending, Slice.set_val_eq] using spent hit
    | none =>
      have same : slots.set i none = slots := by
        rw [Slice.eq_iff, Slice.set_val_eq, ← entry, List.set_getElem_self]
      have skip : firstCause slots flow ((flow, i) :: xs) = firstCause slots flow xs := by
        simp [firstCause, List.getElem?_eq_getElem bound, entry]
      rw [List.length_cons] at room
      obtain ⟨m, inc, val⟩ := success (Usize.add_spec (x := n) (y := 1#usize)
        (by change n.val + 1 ≤ Usize.max; omega))
      obtain ⟨o, examined, after, ran, claim⟩ :=
        ih t m rest valid (by have h : m.val = n.val + 1 := val; omega)
      refine ⟨o, examined, after, ?_, ?_⟩
      · simp only [inc, bind_ok, same, ran]
      · cases o <;> simpa only [Claimed, skip] using claim

/-- The sorted suffix starts at the lower bound for the desired flow. The
first live match is removed exactly once. On a miss no position changes. -/
theorem take_cause {S : Type} (read : Feed S CauseKey) (slots : Pending) (flow : U64)
    (s : S) (xs : List CauseKey) (feed : Reads read s xs)
    (index : ∀ k ∈ xs, IndexedCause slots k) (room : 1 + xs.length ≤ Usize.max) :
    ∃ o examined after, stage.take read slots flow s = ok ((o, examined), after) ∧
      Claimed slots flow xs after o := by
  obtain ⟨o, examined, after, ran, claim⟩ := take_loop read slots flow s xs 1#usize feed index room
  exact ⟨o, examined, after, by simp only [stage.take, ran, bind_ok, uncurry], claim⟩

end StageProof
