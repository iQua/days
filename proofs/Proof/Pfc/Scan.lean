import Proof.Pfc.Ring
import Proof.Pfc.Controllers

/-! Packet views and search in physical queue order. -/
namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

/-- The eight gate bits seen by service selection. -/
def Mask (bits : Aeneas.Std.Array Bool 8#usize) (m : Pfc.PauseMask) : Prop :=
  ∀ i : Nat, i < 8 → bits.val[i]? = some (!Pfc.eligible m i)

abbrev ClassRead (T : Type) :=
  core.ops.function.Fn T PayloadId (core.result.Result Usize ExecutionError)

/-- Payloads in physical order and the class supplied by each immutable packet lookup.
The lookup is independent of the pause mask. -/
structure Rows {T : Type} (lookup : ClassRead T) (ctx : T)
    (left right : Slice PayloadId) (xs : List Waiting) : Prop where
  ids : (left.val ++ right.val).map (·.val) = xs.map Waiting.payload
  fits : xs.length ≤ Usize.max
  priority : ∀ w ∈ xs, w.priority < 8
  read : ∀ w ∈ xs, ∀ id : PayloadId, id.val = w.payload →
    ∃ p, lookup.call ctx id = ok (.Ok p) ∧ p.val = w.priority

variable {T : Type} {lookup : ClassRead T} {ctx : T}
  {left right : Slice PayloadId} {xs : List Waiting}
  {bits : Aeneas.Std.Array Bool 8#usize} {m : Pfc.PauseMask}

theorem Rows.length (rows : Rows lookup ctx left right xs) :
    (left.val ++ right.val).length = xs.length := by
  simpa only [List.length_map] using congrArg List.length rows.ids

theorem Rows.payload (rows : Rows lookup ctx left right xs) (i : Usize)
    (hi : i.val < xs.length) :
    ∃ id, pfc.at PayloadId.Insts.CoreMarkerCopy left right i = ok id ∧
      id.val = xs[i.val].payload := by
  have h : i.val < (left.val ++ right.val).length := by rw [rows.length]; exact hi
  refine ⟨_, at_refines _ _ _ i h, ?_⟩
  have at_i := congrArg (fun ys => ys[i.val]?) rows.ids
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem h, Option.map_some, Option.some.injEq] using at_i

/-- A hit records its position in the full queue and the corresponding payload.
The prefix skipped by the scan contains only blocked classes. -/
def First (m : Pfc.PauseMask) (xs : List Waiting) (start : Nat)
    (hit : Option (Usize × PayloadId)) : Prop :=
  hit.map (fun pair => (pair.1.val, pair.2.val)) =
    (xs.find? fun w => Pfc.eligible m w.priority).map fun w =>
      (start + (xs.takeWhile fun x => !Pfc.eligible m x.priority).length, w.payload)

/-- The slice starts at `base` in physical order. If it has no eligible
waiter, searching the remaining suffix determines the first hit. -/
private theorem from_position (rows : Rows lookup ctx left right xs) (mask : Mask bits m)
    (part : Slice PayloadId) (base i : Usize)
    (fits : base.val + part.val.length ≤ xs.length)
    (at_part : ∀ j : Nat, j < part.val.length →
      part.val[j]? = (left.val ++ right.val)[base.val + j]?)
    (pos : i.val ≤ part.val.length) :
    ∃ hit reads, pfc.scan_slice_loop lookup part base bits ctx i = ok (.Ok (hit, reads)) ∧
      (∀ rest, (hit = none → First m (xs.drop (base.val + part.val.length))
          (base.val + part.val.length) rest) →
        First m (xs.drop (base.val + i.val)) (base.val + i.val) (hit <|> rest)) ∧
      reads.val = (hit.map (fun pair => pair.1.val + 1)).getD (base.val + part.val.length) := by
  have limit := rows.fits
  rw [pfc.scan_slice_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    obtain ⟨last, add, eq⟩ := Protocols.success (Usize.add_spec (x := base) (y := part.len)
      (by simp only [Slice.len_val, Slice.length]; omega))
    rw [Slice.len_val, Slice.length] at eq
    refine ⟨none, last, by simp [add], ?_, eq⟩
    intro rest h
    rw [show i.val = part.val.length by omega]
    exact h rfl
  case isTrue =>
    rename_i hi
    obtain ⟨atIndex, offset, eq⟩ :=
      Protocols.success (Usize.add_spec (x := base) (y := i) (by omega))
    have inRow : atIndex.val < xs.length := by omega
    have mem := List.getElem_mem inRow
    have same : part.val[i.val].val = xs[atIndex.val].payload := by
      have ids := congrArg (fun ys => ys[atIndex.val]?) rows.ids
      have rel := at_part i.val hi
      rw [← eq, List.getElem?_eq_getElem hi] at rel
      simpa only [List.getElem?_map, ← rel, List.getElem?_eq_getElem inRow,
        Option.map_some, Option.some.injEq] using ids
    obtain ⟨p, read, hp⟩ := rows.read _ mem _ same
    have gate := mask _ (rows.priority _ mem)
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi, bind_ok,
      read, core.result.Result.Insts.CoreOpsTry.branch, Array.index_usize, Array.getElem?_Usize_eq,
      hp, gate]
    cases h : Pfc.eligible m xs[atIndex.val].priority
    · obtain ⟨next, add, inc⟩ :=
        Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at inc
      obtain ⟨hit, reads, run, first, count⟩ :=
        from_position rows mask part base next fits at_part (by omega)
      refine ⟨hit, reads, by simpa [add] using run, ?_, count⟩
      intro rest later
      rw [← eq]
      have shift : base.val + next.val = atIndex.val + 1 := by omega
      specialize first rest later
      rw [shift] at first
      simpa [First, List.drop_eq_getElem_cons inRow, h, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using first
    · obtain ⟨next, add, inc⟩ :=
        Protocols.success (Usize.add_spec (x := atIndex) (y := 1#usize) (by scalar_tac))
      refine ⟨some (atIndex, part.val[i.val]), next, by simp [offset, add], ?_, inc⟩
      intro rest _
      rw [← eq]
      unfold First
      rw [List.drop_eq_getElem_cons inRow, List.find?_cons, List.takeWhile_cons]
      simp [h, same]
termination_by part.val.length - i.val
decreasing_by omega

theorem scan_refines (rows : Rows lookup ctx left right xs) (mask : Mask bits m) :
    ∃ hit reads, pfc.scan lookup left right bits ctx = ok (.Ok (hit, reads)) ∧
      First m xs 0 hit ∧ reads.val = (hit.map (fun pair => pair.1.val + 1)).getD xs.length := by
  have length := rows.length
  rw [List.length_append] at length
  obtain ⟨hit, reads, run, first, count⟩ :=
    from_position rows mask left 0#usize 0#usize (by simp; omega)
      (by intro j hj; simp [List.getElem?_append_left hj]) (by simp)
  simp only [show (0#usize).val = 0 by rfl, Nat.zero_add, List.drop_zero] at first
  simp only [pfc.scan, pfc.scan_slice, run, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases hit with
  | some pair =>
    exact ⟨some pair, reads, rfl, first none (by simp), count⟩
  | none =>
    obtain ⟨hit, read, rightRun, next, exactReads⟩ :=
      from_position rows mask right left.len 0#usize
        (by simp only [Slice.len_val, Slice.length, length]; exact le_rfl)
        (by intro j hj; simp [List.getElem?_append_right]) (by simp)
    simp only [Slice.len_val, Slice.length, length, show (0#usize).val = 0 by rfl, Nat.add_zero,
      List.drop_length] at next exactReads
    refine ⟨hit, read, rightRun, first hit (fun _ => ?_), exactReads⟩
    have rest := next none (by simp [First])
    cases hit <;> exact rest

end PfcControl.Switch
