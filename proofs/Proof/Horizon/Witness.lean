import Proof.Horizon.Index
import Proof.Horizon.Rule

/-! # Concrete cases for the index and the rule

What the shipped code returns for these values follows from the theorems. -/

namespace HorizonProof

open Aeneas Aeneas.Std Result RustTime

/-- A pending event at `time`. Only the time is read. -/
def due (time : U64) : Option event.EventKey := some ⟨time, 0#u16, 0#u64, 0#u64⟩

/-- **The index with three processes.** The processes in the slots 2 and 0 are both due at 7 ns, the one in slot 1 at 9 ns. `peek_min`
    returns the entry with the lower node id of the two. When that process has nothing left to do, it returns the other one. A slot that does
    not exist is refused. -/
theorem index_case : ∃ a b c d e : Index, ∃ p q r r' s s' t : U64,
    cpu.OwnerFrontierIndex.new 3#usize = ok a ∧
    cpu.OwnerFrontierIndex.update a 2#usize 5#u64 (due 7#u64) 0#u64 = ok (.Ok (), b, p) ∧
    cpu.OwnerFrontierIndex.update b 0#usize 3#u64 (due 7#u64) p = ok (.Ok (), c, q) ∧
    cpu.OwnerFrontierIndex.update c 1#usize 4#u64 (due 9#u64) q = ok (.Ok (), d, r) ∧
    cpu.OwnerFrontierIndex.peek_min d 0#u64 r = ok (some ⟨7#u64, 3#u64, 0#usize⟩, d, 0#u64, r') ∧
    cpu.OwnerFrontierIndex.update d 0#usize 3#u64 none r' = ok (.Ok (), e, s) ∧
    cpu.OwnerFrontierIndex.peek_min e 0#u64 s = ok (some ⟨7#u64, 5#u64, 2#usize⟩, e, 0#u64, s') ∧
    cpu.OwnerFrontierIndex.update e 3#usize 9#u64 (due 7#u64) s' = ok (.Err (.UnknownNode 9#u64), e, t) := by
  have told {time node : U64} {f : Entry} (is : some (time, node) = some (f.time_ns, f.node)) : f.time_ns.val = time.val ∧ f.node.val = node.val := by
    simp only [Option.some.injEq, Prod.mk.injEq] at is
    exact ⟨is.1 ▸ rfl, is.2 ▸ rfl⟩
  obtain ⟨a, runA, goodA, sizeA, isA⟩ := new_refines 3#usize
  obtain ⟨_, b, p, runB, goodB, sizeB, isB⟩ := update_refines goodA 2#usize 5#u64 (due 7#u64) 0#u64
  rw [ite_eq_left (by rw [sizeA]; decide)] at isB
  obtain ⟨rfl, isB⟩ := isB
  obtain ⟨_, c, q, runC, goodC, sizeC, isC⟩ := update_refines goodB 0#usize 3#u64 (due 7#u64) p
  rw [ite_eq_left (by rw [sizeB, sizeA]; decide)] at isC
  obtain ⟨rfl, isC⟩ := isC
  obtain ⟨_, d, r, runD, goodD, sizeD, isD⟩ := update_refines goodC 1#usize 4#u64 (due 9#u64) q
  rw [ite_eq_left (by rw [sizeC, sizeB, sizeA]; decide)] at isD
  obtain ⟨rfl, isD⟩ := isD
  have map : ∀ slot, entries d slot = if slot = 1 then some (9#u64, 4#u64) else if slot = 0 then some (7#u64, 3#u64) else
      if slot = 2 then some (7#u64, 5#u64) else none := by
    intro slot
    rw [isD, isC, isB, isA]
    simp only [Function.update_apply, due, Option.map_some]
    rfl
  obtain ⟨peeked, r', runP, isPeeked⟩ := peek_min_refines goodD 0#u64 r
  have first : Least (entries d) (some ⟨7#u64, 3#u64, 0#usize⟩) := by
    refine ⟨by rw [map]; rfl, fun f is => ?_⟩
    rw [map] at is
    unfold Before
    split_ifs at is with at1 at0 at2
    · rw [(told is).1, (told is).2, at1]; decide
    · rw [(told is).1, (told is).2, at0]; decide
    · rw [(told is).1, (told is).2, at2]; decide
  obtain rfl := isPeeked.eq first
  obtain ⟨_, e, s, runE, goodE, sizeE, isE⟩ := update_refines goodD 0#usize 3#u64 none r'
  rw [ite_eq_left (by rw [sizeD, sizeC, sizeB, sizeA]; decide)] at isE
  obtain ⟨rfl, isE⟩ := isE
  have map : ∀ slot, entries e slot = if slot = 1 then some (9#u64, 4#u64) else if slot = 2 then some (7#u64, 5#u64) else none := by
    intro slot
    rw [isE, Function.update_apply, map]
    change (if slot = 0 then none else _) = _
    split_ifs <;> first | rfl | omega
  obtain ⟨next, s', runF, isNext⟩ := peek_min_refines goodE 0#u64 s
  have second : Least (entries e) (some ⟨7#u64, 5#u64, 2#usize⟩) := by
    refine ⟨by rw [map]; rfl, fun f is => ?_⟩
    rw [map] at is
    unfold Before
    split_ifs at is with at1 at2
    · rw [(told is).1, (told is).2, at1]; decide
    · rw [(told is).1, (told is).2, at2]; decide
  obtain rfl := isNext.eq second
  obtain ⟨_, f, t, runG, _, _, isG⟩ := update_refines goodE 3#usize 9#u64 (due 7#u64) s'
  rw [ite_eq_right (by rw [sizeE, sizeD, sizeC, sizeB, sizeA]; decide)] at isG
  obtain ⟨rfl, rfl⟩ := isG
  exact ⟨a, b, c, d, _, p, q, r, r', s, s', t, runA, runB, runC, runD, runP, runE, runF, runG⟩

/-- **The rule for three workers**, one of them idle. The least pending time is 10 ns. With a least delay of 5 ns the round ends at 15 ns, and with a
    delay of 500 ns at the end of the run. A run that ends at 10 ns is over. Near the end of the clock, the sum is capped at 2^64. -/
theorem rule_case (minima late : Slice (Option U64)) (is : minima.val = [some 30#u64, none, some 10#u64])
    (isLate : late.val = [some 18446744073709551615#u64]) :
    cpu.next_horizon minima (some 5#u64) 100#u128 = ok (some (10#u64, 15#u128)) ∧
    cpu.next_horizon minima (some 500#u64) 100#u128 = ok (some (10#u64, 100#u128)) ∧
    cpu.next_horizon minima (some 5#u64) 10#u128 = ok none ∧
    cpu.next_horizon late (some 5#u64) 18446744073709551616#u128 = ok (some (18446744073709551615#u64, 18446744073709551616#u128)) := by
  have at' {reports : Slice (Option U64)} {delay : Option U64} {stop horizon : U128} {first : U64} (before : first.val < stop.val)
      (least : LeastTime reports.val (some first)) (sum : horizonFrom first.val delay stop.val = horizon.val) :
      cpu.next_horizon reports delay stop = ok (some (first, horizon)) := by
    obtain ⟨r, run, over, goes⟩ := next_horizon_refines reports delay stop
    cases r with
    | none => exact absurd (over.mp rfl first least.1) (by omega)
    | some pair =>
      obtain ⟨first', horizon'⟩ := pair
      obtain ⟨least', eq⟩ := goes _ _ rfl
      obtain rfl : first' = first := UScalar.eq_of_val_eq (Nat.le_antisymm (least'.2 _ least.1) (least.2 _ least'.1))
      obtain rfl : horizon' = horizon := UScalar.eq_of_val_eq (eq.trans sum)
      exact run
  have ten : LeastTime minima.val (some 10#u64) := by
    rw [is]
    refine ⟨by simp, fun t told => ?_⟩
    simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, List.not_mem_nil, or_false, false_or] at told
    rcases told with rfl | rfl <;> decide
  refine ⟨at' (by decide) ten (by decide), at' (by decide) ten (by decide), ?_, at' (by decide) ?_ (by decide)⟩
  · obtain ⟨r, run, over, _⟩ := next_horizon_refines minima (some 5#u64) 10#u128
    rw [run, over.mpr fun t told => ten.2 t told]
  · rw [isLate]
    exact ⟨by simp, fun t told => by simp only [List.mem_singleton, Option.some.injEq] at told; exact told ▸ Nat.le_refl _⟩

end HorizonProof
