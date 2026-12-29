import Proof.RoundRobin.State

/-! Configuration supplies relative weights. The live builder first
finds their minimum, then replaces each entry with a checked byte
grant. The proof tracks the converted prefix and unconverted suffix. -/

namespace RoundProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open RustTime.model

private theorem readWeight (w : Vec U64) (i : Usize) (lt : i.val < w.len.val) :
    ∃ x, w.index_usize i = ok x ∧
      (values w)[i.val]'(by rwa [length_eq]) = x.val := by
  obtain ⟨x, read, eq⟩ := word w i lt
  rw [List.getElem!_toArray, getElem!_pos _ i.val (by rwa [length_eq])] at eq
  exact ⟨x, read, eq⟩

theorem minimum_refines (w : Vec U64) (m : U64) (i : Usize) :
    ∃ a, DrrSchedulerState.from_weights_loop0 w m i = ok a ∧
      a.val = ((values w).drop i.val).foldl min m.val := by
  rw [DrrSchedulerState.from_weights_loop0]
  simp only [UScalar.lt_equiv]
  split
  case isFalse =>
    rename_i stop
    exact ⟨m, rfl, by rw [List.drop_eq_nil_of_le (by rw [length_eq]; omega)]; rfl⟩
  case isTrue =>
    rename_i lt
    obtain ⟨x, read, eq⟩ := readWeight w i lt
    obtain ⟨j, add, step, _, _⟩ := cursor_step i w.len lt
    have takeMin : (if x.val < m.val then ok x else ok m) = ok (if x.val < m.val then x else m) := by
      split <;> rfl
    have folded : (if x.val < m.val then x else m).val = min m.val x.val := by
      split <;> omega
    obtain ⟨a, run, result⟩ := minimum_refines w (if x.val < m.val then x else m) j
    refine ⟨a, ?_, ?_⟩
    · simp only [Vec.index_slice_index, read, bind_ok, takeMin, add, run]
    · rw [List.drop_eq_getElem_cons (show i.val < (values w).length by rwa [length_eq]),
        List.foldl_cons, eq, result, step, folded]
termination_by w.len.val - i.val
decreasing_by omega

private def scaled (xs : List Nat) (m i : Nat) : Option RoundSpec.State :=
  if (xs.drop i).all (fun w => 1500 * w < 2^64) then
    some (RoundSpec.fresh .drr (xs.take i ++ (xs.drop i).map (fun w => 1500 * w / m)))
  else none

private theorem scale_set (xs : List Nat) (m i q : Nat) (lt : i < xs.length)
    (fit : 1500 * xs[i] < 2^64) (eq : q = 1500 * xs[i] / m) :
    scaled (xs.set i q) m (i+1) = scaled xs m i := by
  have size : i < (xs.set i q).length := by simpa using lt
  unfold scaled
  rw [List.drop_set_of_lt (by omega), List.take_succ_eq_append_getElem size,
    List.take_set_of_le le_rfl, List.getElem_set_self, List.drop_eq_getElem_cons lt]
  simp only [List.all_cons, decide_eq_true fit, Bool.true_and, List.map_cons, eq,
    List.append_assoc, List.singleton_append]

theorem scale_refines (w : Vec U64) (m : U64) (nz : 0 < m.val) (i : Usize) :
    ∃ result, DrrSchedulerState.from_weights_loop1 w m i = ok result ∧
      result.map drrState = scaled (values w) m.val i.val := by
  rw [DrrSchedulerState.from_weights_loop1]
  simp only [UScalar.lt_equiv]
  split
  case isFalse =>
    rename_i stop
    obtain ⟨s, run, eq⟩ := drr_fresh w
    have done : (values w).length ≤ i.val := by rw [length_eq]; omega
    exact ⟨some s, by rw [run, bind_ok], by
      simp [scaled, List.drop_eq_nil_of_le done, List.take_of_length_le done, eq]⟩
  case isTrue =>
    rename_i lt
    have inside : i.val < (values w).length := by rwa [length_eq]
    obtain ⟨x, read, eq⟩ := readWeight w i lt
    have check := U64.checked_mul_bv_spec 1500#u64 x
    have unit : (1500#u64).val = 1500 := rfl
    simp only [Vec.index_slice_index, read, bind_ok, lift, RustTime.core.option.Option.and_then]
    cases product : U64.checked_mul 1500#u64 x with
    | none =>
      rw [product] at check
      change U64.max < (1500#u64).val * x.val at check
      rw [unit, U64.max_eq] at check
      have over : ¬ 1500 * (values w)[i.val] < 2^64 := by rw [eq]; omega
      refine ⟨none, by simp only [bind_ok], ?_⟩
      unfold scaled
      rw [List.drop_eq_getElem_cons inside, List.all_cons]
      simp only [decide_eq_false over, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    | some bytes =>
      rw [product] at check
      have fit := check.1
      have productEq := check.2.1
      rw [unit, U64.max_eq] at fit
      rw [unit] at productEq
      simp only [DrrSchedulerState.from_weights.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
        bind_ok]
      have div := U64.checked_div_bv_spec bytes m
      cases quotient : U64.checked_div bytes m with
      | none =>
        rw [quotient] at div
        exact (Nat.ne_of_gt nz (show m.val = 0 from div)).elim
      | some q =>
        rw [quotient] at div
        obtain ⟨j, add, step, _, _⟩ := cursor_step i w.len lt
        obtain ⟨res, run, saved⟩ := scale_refines (w.set i q) m nz j
        refine ⟨res, ?_, ?_⟩
        · simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, read, add, bind_ok, bind_tc_ok, uncurry, run]
        · rw [saved, values_set, step]
          apply scale_set _ _ _ _ inside
          · rw [eq]; omega
          · rw [eq, div.2.1, productEq]
termination_by w.len.val - i.val
decreasing_by rw [same_length]; omega

/-- All positive nonempty weight lists, including those whose quantum
product overflows but whose mathematical quotient would fit. -/
theorem startup_refines (w : Vec U64) (live : values w ≠ []) (pos : ∀ x ∈ values w, 0 < x) :
    ∃ result, DrrSchedulerState.from_weights w = ok result ∧
      result.map drrState = (RoundSpec.quanta (values w)).map (RoundSpec.fresh .drr) := by
  obtain ⟨m, run, eq⟩ := minimum_refines w core.num.U64.MAX 0#usize
  have actual : (values w).min? = some m.val := by
    simp only [show (0#usize).val = 0 by simp, List.drop_zero] at eq
    cases first : values w with
    | nil => contradiction
    | cons x xs =>
      have mem : x ∈ values w := by rw [first]; simp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
      have top : a.val ≤ core.num.U64.MAX.val := U64.le_max a
      rw [first, List.foldl_cons, Nat.min_eq_right top] at eq
      rw [List.min?_cons', eq]
  obtain ⟨result, scaledRun, state⟩ := scale_refines w m (pos _ (List.min?_mem actual)) 0#usize
  have nonempty : w.length ≠ 0 := by simpa [values, Vec.length] using live
  refine ⟨result, ?_, ?_⟩
  · simp [DrrSchedulerState.from_weights, run, Vec.is_empty, nonempty, scaledRun]
  · rw [state]
    simp [scaled, RoundSpec.quanta, actual]

private theorem fresh_shape {kind : RoundSpec.Kind} {q d : Vec U64} {u : U64}
    {ys : List Nat} (state : profile kind q d u = RoundSpec.fresh kind ys)
    (live : ys ≠ []) (pos : ∀ x ∈ ys, 0 < x) : Shape q d u := by
  have shares : values q = ys := congrArg RoundSpec.State.shares state
  have cursor : u.val = (RoundSpec.fresh kind ys).cursor := congrArg RoundSpec.State.cursor state
  have counters : values d = List.replicate ys.length 0 :=
    congrArg RoundSpec.State.counters state
  rw [Shape, Drr.WellFormed, shares, cursor, counters, List.length_replicate]
  refine ⟨?_, rfl, pos⟩
  have positive := List.length_pos_iff.mpr live
  cases kind <;> simp only [RoundSpec.fresh] <;> omega

/-- Successful conversion of admitted weights establishes the service
guard. Even the smallest class receives at least one 1500-byte unit. -/
theorem drr_starts_ready (w : Vec U64) (live : values w ≠ []) (pos : ∀ x ∈ values w, 0 < x)
    (s : DrrSchedulerState) (run : DrrSchedulerState.from_weights w = ok (some s)) :
    Shape s.quanta_bytes s.deficits_bytes s.current_class ∧
      ∀ q ∈ values s.quanta_bytes, 1500 ≤ q := by
  obtain ⟨result, built, state⟩ := startup_refines w live pos
  rw [run, ok.injEq] at built
  subst result
  have minimum := List.min?_eq_some_min live
  rw [RoundSpec.quanta, minimum] at state
  split at state
  · simp only [Option.map_some, Option.some.injEq, Option.getD_some] at state
    have lower : ∀ q ∈ (values w).map (fun x => 1500 * x / (values w).min live), 1500 ≤ q := by
      intro q member
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp member
      have small := List.min?_eq_some_iff.mp minimum
      exact (Nat.le_div_iff_mul_le (pos _ small.1)).mpr (Nat.mul_le_mul_left _ (small.2 _ mem))
    refine ⟨fresh_shape state (by simpa using live) (fun q h => lt_of_lt_of_le (by decide) (lower q h)), ?_⟩
    have shares : values s.quanta_bytes = (values w).map (fun x => 1500 * x / (values w).min live) :=
      congrArg RoundSpec.State.shares state
    rwa [shares]
  · cases state

theorem wrr_starts_ready (w : Vec U64) (live : values w ≠ []) (pos : ∀ x ∈ values w, 0 < x) :
    ∃ s, WrrSchedulerState.new w = ok s ∧
      Shape s.weights s.packets_sent_in_round s.current_class := by
  obtain ⟨s, run, state⟩ := wrr_fresh w
  exact ⟨s, run, fresh_shape state live pos⟩

end RoundProof
