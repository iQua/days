import Proof.Horizon.Heap

/-! # The rule for the horizon of a round

`next_horizon` (`executor/src/cpu.rs`) is the rule of the coordinator of the multicore engine. For the least pending time S, the least channel
delay L and the end G of the run it returns S and the horizon `min G (S + L)`, where the sum is capped at 2^64, and it returns `None` exactly
when nothing is pending before G. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime

/-- `least` is the least of the times in `reports`, or there is none. -/
def LeastTime (reports : List (Option U64)) : Option U64 → Prop
  | none => ∀ t, some t ∉ reports
  | some s => some s ∈ reports ∧ ∀ t, some t ∈ reports → s.val ≤ t.val

/-- The three arms of the loop. -/
private def lesser : Option U64 → Option U64 → Option U64
  | none, right => right
  | some left, none => some left
  | some left, some right => some (core.cmp.impls.OrdU64.min left right)

private theorem LeastTime.next {seen : List (Option U64)} {least : Option U64} (before : LeastTime seen least) :
    ∀ report, LeastTime (seen ++ [report]) (lesser least report) := by
  have min (a b : U64) : (core.cmp.impls.OrdU64.min a b).val = Min.min a.val b.val := core.cmp.impls.OrdU64.min_val a b
  have pick (a b : U64) : core.cmp.impls.OrdU64.min a b = a ∨ core.cmp.impls.OrdU64.min a b = b := by
    simp only [UScalar.eq_equiv, min]; omega
  intro report
  cases least <;> cases report <;>
    simp only [lesser, LeastTime, List.mem_append, List.mem_singleton, Option.some.injEq, reduceCtorEq, or_false] at *
  · exact before
  · exact ⟨.inr trivial, fun t is => is.elim (fun mem => absurd mem (before t)) fun is => is ▸ le_rfl⟩
  · exact before
  · rename_i left right
    refine ⟨(pick left right).elim (fun is => .inl (by rw [is]; exact before.1)) .inr, fun t is => ?_⟩
    rw [min]
    rcases is with mem | rfl
    · exact (Nat.min_le_left ..).trans (before.2 t mem)
    · exact Nat.min_le_right ..

private theorem minimum_loop (minima : Slice (Option U64)) (todo : Nat) :
    ∀ (i : Nat) (least : Option U64), minima.val.length = i + todo → LeastTime (minima.val.take i) least →
      ∃ r, cpu.next_horizon_loop ⟨minima, i⟩ least = ok r ∧ LeastTime minima.val r := by
  induction todo with
  | zero =>
    intro i least all before
    rw [cpu.next_horizon_loop, core.slice.iter.IteratorSliceIter.next, dite_eq_right (by simp; omega)]
    simp only [bind_ok, uncurry]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at before⟩
  | succ todo ih =>
    intro i least all before
    have inside : i < minima.val.length := by omega
    have step := before.next minima.val[i]
    rw [← List.take_succ_eq_append_getElem inside] at step
    have rest := ih (i + 1) _ (by omega) step
    rw [cpu.next_horizon_loop, core.slice.iter.IteratorSliceIter.next, dite_eq_left (by simpa using inside)]
    simp only [bind_ok, uncurry, lift]
    rw [show minima.val[i] = minima[i] from rfl] at rest
    generalize minima[i] = report at *
    cases least <;> cases report <;> exact rest

/-- The horizon of the round that starts at time `first`. -/
def horizonFrom (first : Nat) (delay : Option U64) (stop : Nat) : Nat :=
  min stop (min (2 ^ 64) (match delay with | some d => first + d.val | none => 2 ^ 64))

/-- **The horizon that the coordinator chooses.** -/
theorem next_horizon_refines (minima : Slice (Option U64)) (delay : Option U64) (stop : U128) :
    ∃ r, cpu.next_horizon minima delay stop = ok r ∧ (r = none ↔ ∀ t, some t ∈ minima.val → stop.val ≤ t.val) ∧
      ∀ first horizon, r = some (first, horizon) → LeastTime minima.val (some first) ∧ horizon.val = horizonFrom first.val delay stop.val := by
  obtain ⟨least, run, is⟩ := minimum_loop minima _ 0 none (Nat.zero_add _).symm (by simp [LeastTime])
  have wide (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := core.convert.num.FromU128U64.from_val_eq _
  obtain ⟨last, cap, isCap⟩ : ∃ last, cpu.TIME_AFTER_U64_MAX = ok last ∧ last.val = 2 ^ 64 := by
    unfold cpu.TIME_AFTER_U64_MAX
    exact ⟨_, rfl, rfl⟩
  have min (a b : U128) : (core.cmp.impls.OrdU128.min a b).val = Min.min a.val b.val := core.cmp.impls.OrdU128.min_val a b
  unfold cpu.next_horizon
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, run, bind_ok, cap, lift]
  cases least with
  | none =>
    simp only [RustTime.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      RustTime.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    exact ⟨none, rfl, ⟨fun _ t mem => absurd mem (is t), fun _ => rfl⟩, by simp⟩
  | some first =>
    simp only [RustTime.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    by_cases late : stop.val ≤ first.val
    · rw [ite_eq_left (show core.convert.num.FromU128U64.from first ≥ stop by rw [ge_iff_le, UScalar.le_equiv, wide]; exact late)]
      exact ⟨none, rfl, ⟨fun _ t mem => late.trans (is.2 t mem), fun _ => rfl⟩, by simp⟩
    · rw [ite_eq_right (show ¬ core.convert.num.FromU128U64.from first ≥ stop by rw [ge_iff_le, UScalar.le_equiv, wide]; exact late)]
      have some' : ¬ ∀ t, some t ∈ minima.val → stop.val ≤ t.val := fun all => late (all first is.1)
      cases delay with
      | none =>
        simp only [bind_ok]
        refine ⟨some _, rfl, ⟨by simp, fun all => absurd all some'⟩, fun a b eq => ?_⟩
        cases eq
        exact ⟨is, by rw [min, isCap]; rfl⟩
      | some d =>
        obtain ⟨sum, add, isSum⟩ := success (U128.add_spec (x := core.convert.num.FromU128U64.from first) (y := core.convert.num.FromU128U64.from d)
          (by rw [wide, wide]; scalar_tac))
        simp only [bind_ok, add]
        refine ⟨some _, rfl, ⟨by simp, fun all => absurd all some'⟩, fun a b eq => ?_⟩
        cases eq
        exact ⟨is, by rw [min, min, isCap, isSum, wide, wide, Nat.min_comm (_ + _)]; rfl⟩

end HorizonProof
