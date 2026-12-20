import Proof.Credit.Units

/-! Link totals at checkpoint admission. All sums above the machine
interface are naturals. Even a checked overflow is a refusal of an
unbalanced image, because the grant fits in a single 64-bit word. -/

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate.credit CreditSpec

abbrev wide (x : U64) : U128 := core.convert.num.FromU128U64.from x

private theorem wideEq (x : U64) : core.convert.num.FromU128U64.from x = wide x := rfl

@[simp] theorem wide_val (x : U64) : (wide x).val = x.val :=
  core.convert.num.FromU128U64.from_val_eq x

theorem add128 {x y z : U128} (h : U128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := U128.checked_add_bv_spec x y
  rw [h] at spec
  exact spec.2.1

theorem add128_none {x y : U128} (h : U128.checked_add x y = none) :
    U128.max < x.val + y.val := by
  have spec := U128.checked_add_bv_spec x y
  rw [h] at spec
  exact spec

/-- Exact one-link predicate in the live validator, including refusal
on intermediate overflow. -/
theorem conservation_iff (c : CreditEgressState) (d w r : U128) :
    conservation c d w r = ok (.Ok ()) ↔
      c.available_credits.val + d.val + w.val + r.val = c.initial_credits.val := by
  have limit : c.initial_credits.val ≤ U128.max := by
    have := c.initial_credits.hBounds
    rw [U128.max_eq]
    scalar_tac
  unfold conservation
  cases h : U128.checked_add (wide c.available_credits) d with
  | none =>
    have big := add128_none h
    rw [wide_val] at big
    simp [lift, wideEq, h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    omega
  | some x =>
    have vx := add128 h
    rw [wide_val] at vx
    simp only [lift, bind_ok, wideEq, h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    cases hw : U128.checked_add x w with
    | none =>
      have big := add128_none hw
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      omega
    | some y =>
      have vy := add128 hw
      simp only [bind_ok]
      cases hr : U128.checked_add y r with
      | none =>
        have big := add128_none hr
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        omega
      | some z =>
        have vz := add128 hr
        simp only [bind_ok,
          bne_iff_ne, ne_eq, UScalar.eq_equiv, wide_val, vz, vy, vx]
        split <;> simp_all

theorem downstream_iff (i : CreditIngressState) (w z : U128) :
    downstream i w = ok (.Ok (), z) ↔
      z.val = w.val + (pool i).held + (pool i).owed := by
  have bound : z.val ≤ U128.max := by scalar_tac
  unfold downstream pool
  cases h : U128.checked_add w (wide i.occupancy_units) with
  | none =>
    have big := add128_none h
    rw [wide_val] at big
    simp [lift, wideEq, h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    omega
  | some x =>
    have vx := add128 h
    rw [wide_val] at vx
    simp only [lift, bind_ok, wideEq, h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    cases ho : U128.checked_add x (wide i.pending_return_units) with
    | none =>
      have big := add128_none ho
      rw [wide_val] at big
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      omega
    | some y =>
      have vy := add128 ho
      rw [wide_val] at vy
      simp [UScalar.eq_equiv, vx, vy]
      omega

/-- The validator groups the raw ingress inventory by directed link.
These are the successful updates of one entry, in any enumeration order. -/
inductive Downstream : U128 → List CreditIngressState → U128 → Prop where
  | nil (w) : Downstream w [] w
  | cons {w x z i is} : downstream i w = ok (.Ok (), x) → Downstream x is z →
      Downstream w (i :: is) z

theorem downstream_sum {w z : U128} {is : List CreditIngressState} (run : Downstream w is z) :
    z.val = w.val + ((is.map pool).map Pool.held).sum + ((is.map pool).map Pool.owed).sum := by
  induction run with
  | nil => simp
  | cons step _ ih =>
    have eq := (downstream_iff ..).mp step
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sent_refines (c : CreditEgressState) (q : 0 < c.unit_bytes.val)
    (size : U64) (d : U128) (room : d.val + cost c.unit_bytes.val size.val ≤ U128.max) :
    ∃ d', sent c size d = ok d' ∧ d'.val = d.val + cost c.unit_bytes.val size.val := by
  obtain ⟨n, units, val⟩ := egress_units c size q
  obtain ⟨d', add, amount⟩ := Protocols.success (U128.add_spec (x := d) (y := wide n)
    (by rw [wide_val, val]; exact room))
  exact ⟨d', by simp [sent, units, lift]; exact add, by rw [amount, wide_val, val]⟩

/-- Every routed forward arrival is counted in units of its own packet. -/
inductive Forward (c : CreditEgressState) : U128 → List U64 → U128 → Prop where
  | nil (d) : Forward c d [] d
  | cons {d x z bytes rest} : sent c bytes d = ok x → Forward c x rest z →
      Forward c d (bytes :: rest) z

theorem forward_sum {c : CreditEgressState} (q : 0 < c.unit_bytes.val)
    {d z : U128} {sizes : List U64} (run : Forward c d sizes z) :
    z.val = d.val + ((sizes.map UScalar.val).map (cost c.unit_bytes.val)).sum := by
  induction run with
  | nil => simp
  | @cons d x z bytes rest step _ ih =>
    obtain ⟨n, units, val⟩ := egress_units c bytes q
    simp only [sent, units, bind_ok, lift] at step
    have eq := UScalar.add_equiv d (wide n)
    rw [step] at eq
    have add := eq.2.1
    rw [wide_val, val] at add
    simp only [List.map_cons, List.sum_cons]
    omega

end CreditProof
