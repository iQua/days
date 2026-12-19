import Proof.Pfc.ValidatedTable
import Proof.Time.Key

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate.pfc.reserve

theorem added {x y z : U64} (run : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have result := U64.checked_add_bv_spec x y
  rw [run] at result
  exact result.2.1

theorem multiplied {x y z : U64} (run : U64.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have result := U64.checked_mul_bv_spec x y
  rw [run] at result
  exact result.2.1

theorem plus_wide {x y z : U128} (run : x + y = ok z) : z.val = x.val + y.val := by
  have result := UScalar.add_equiv x y
  simp [run] at result
  exact result.2.1

theorem minus_one {x y : U64} (run : x - 1#u64 = ok y) : x.val = y.val + 1 := by
  have result := UScalar.sub_equiv x 1#u64
  simp [run] at result
  exact result.2.1

private theorem convert {x : U128} {y : U64}
    (run : RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y)) :
    y.val = x.val := by
  unfold RustTime.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from at run
  split at run
  · simp at run
  rename_i bound
  simp only [lift, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at run
  rw [← run]
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem generated_events {transmissions emissions : U128} {count : U64}
    (run : generated transmissions emissions = ok (.Ok count)) :
    count.val = 3 * transmissions.val + emissions.val := by
  unfold generated at run
  obtain ⟨left, service, run⟩ := bound run
  cases left with
  | Err => simp at run
  | Ok n =>
    have amount := convert service
    cases product : U64.checked_mul n 3#u64 with
    | none =>
      simp [lift, product, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at run
    | some size =>
      simp only [lift, product, bind_ok, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch] at run
      obtain ⟨right, extra, run⟩ := bound run
      cases right with
      | Err => simp at run
      | Ok ordinary =>
        cases sum : U64.checked_add size ordinary with
        | none => simp [sum] at run
        | some total =>
          simp [sum] at run
          rw [← run, added sum, multiplied product, convert extra, amount]
          simp [Nat.mul_comm]

/-- Checking the last strided payload covers every earlier slot. -/
theorem earlier {node : NodeId} {nodes last id : U64}
    (run : PayloadId.from_node_sequence node nodes last = ok (some id))
    (i : Nat) (before : i ≤ last.val) : i + 1 < 2^64 ∧ i * nodes.val + node.val < 2^64 := by
  have check := EventProof.from_node_sequence_refines node nodes last
  dsimp only at check
  split at check
  case isFalse => simp [run] at check
  case isTrue h =>
    have grow := Nat.mul_le_mul_right nodes.val before
    rw [Nat.mul_comm last.val] at grow
    rw [U64.max_eq] at h
    omega

theorem reserved {node : NodeId} {nodes next controls : U64} {transmissions emissions : U128}
    (run : reserve_events node nodes next (transmissions, emissions) controls = ok (.Ok ())) :
    fits node.val nodes.val next.val transmissions.val (emissions.val + controls.val)
      (decide (controls.val ≠ 0)) := by
  simp only [reserve_events, lift, bind_ok] at run
  obtain ⟨all, put, run⟩ := bound run
  have extras := plus_wide put
  rw [core.convert.num.FromU128U64.from_val_eq] at extras
  obtain ⟨cost, forecast, run⟩ := bound run
  cases cost with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok count =>
    have total := generated_events forecast
    rw [extras] at total
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bne_iff_ne] at run
    intro i within
    split at run
    case isFalse off =>
      cases cursor : U64.checked_add next count with
      | none => simp [cursor, core.option.Option.is_none] at run
      | some edge =>
        have last := added cursor
        have limit : edge.val < 2^64 := by scalar_tac
        exact ⟨by omega, by simp [not_ne_iff.mp off]⟩
    case isTrue =>
      have positive : count ≠ 0#u64 := by rw [ne_eq, UScalar.eq_equiv]; simp; omega
      rw [ite_eq_left positive] at run
      obtain ⟨smaller, subtract, run⟩ := bound run
      have one := minus_one subtract
      cases upper : U64.checked_add next smaller with
      | none =>
        simp [upper, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at run
      | some last =>
        simp only [upper, core.option.Option.ok_or, bind_ok] at run
        obtain ⟨payload, identify, run⟩ := bound run
        cases payload with
        | none => simp [core.option.Option.is_none] at run
        | some id =>
          have top := added upper
          have verified := earlier identify (next.val + i) (by omega)
          exact ⟨verified.1, fun _ => verified.2⟩

private theorem prior_loop_below {next : U64} {owned : Slice U64} (i : Usize)
    (run : prior_loop next owned i = ok (.Ok ())) :
    ∀ n ∈ owned.val.drop i.val, n.val < next.val := by
  rw [prior_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop => simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt stop)]
  case isTrue more =>
    obtain ⟨k, index, run⟩ := bound run
    split at run
    · simp at run
    rename_i earlier
    obtain ⟨j, inc, succ⟩ := increment i (by scalar_tac)
    simp only [inc, bind_ok] at run
    have tail := prior_loop_below j run
    rw [List.drop_eq_getElem_cons more, ← succ, (List.getElem?_eq_some_iff.mp (read index)).choose_spec]
    simp only [ge_iff_le, UScalar.le_equiv] at earlier
    rintro n member
    rcases List.mem_cons.mp member with rfl | there
    · omega
    · exact tail _ there
termination_by owned.val.length - i.val
decreasing_by omega

/-- A validated node is ahead of every existing event origin. A switch
also starts past every imported payload in its strided partition, even
when no new control is expected. No last-slot arithmetic is assumed. -/
theorem origin_valid {node : NodeDescriptor} {nodes next controls : U64}
    {maximum : Option U64} {owned : Slice U64} {transmissions emissions : U128}
    (run : origin node nodes next maximum owned (transmissions, emissions) controls =
      ok (.Ok ())) :
    (∀ n, maximum = some n → n.val < next.val) ∧
    (node.kind = .Switch → ∀ n ∈ owned.val, n.val < next.val) ∧
    fits node.id.val nodes.val next.val transmissions.val (emissions.val + controls.val)
      (decide (controls.val ≠ 0)) := by
  have after : ∀ n, maximum = some n → n.val < next.val := by
    rintro n rfl
    simp only [origin, UScalar.le_equiv] at run
    split at run
    · simp at run
    omega
  refine ⟨after, ?_⟩
  cases maximum <;> simp only [origin] at run
  case' some n =>
    simp only [UScalar.le_equiv, ite_eq_right (not_le.mpr (after n rfl))] at run
  all_goals
    cases kind : node.kind <;> simp only [kind, Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    case Host => exact ⟨by simp, reserved run⟩
    case Switch =>
      obtain ⟨passed, initial, run⟩ := bound run
      cases passed with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at run
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        exact ⟨fun _ => by simpa using prior_loop_below 0#usize initial, reserved run⟩

end PfcControl.Validated
