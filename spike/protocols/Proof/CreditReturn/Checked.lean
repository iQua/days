import Proof.CreditReturn.Step

/-! The validator at validate.rs:2373–2429 aggregates ingress balances
    independently for each controlled link. The list projection and the
    outer checked additions here are composed by hand. The three Rust
    `and_then` callbacks are extracted intact. -/

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image
open RustCreditReturn.validate.validate_credit_conservation

abbrev wide := core.convert.num.FromU128U64.from

abbrev addPending := closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once
abbrev addDownstream := closure_2.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once
abbrev addReturns := closure_3.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once

def chain (r : Result (Option U128)) (f : U128 → Result (Option U128)) :
    Result (Option U128) := do
  let o ← r
  match o with
  | none => ok none
  | some v => f v

def addIngress (s : CreditIngressState) (acc : U128) : Result (Option U128) :=
  chain (ok (U128.checked_add acc (wide s.occupancy_units))) (addPending s)

def downstream (link : U64) : List CreditIngressState → U128 → Result (Option U128)
  | [], acc => ok (some acc)
  | s :: ss, acc =>
    if s.controlled_link = link then chain (addIngress s acc) (downstream link ss)
    else downstream link ss acc

def checkedTotal (link : U64) (e : CreditEgressState) (data returns : U128)
    (ss : List CreditIngressState) : Result (Option U128) :=
  chain (downstream link ss 0#u128) fun d =>
    chain (chain (ok (U128.checked_add (wide e.available_credits) data)) (addDownstream d))
      (addReturns returns)

def Accepts (link : U64) (e : CreditEgressState) (data returns : U128)
    (ss : List CreditIngressState) : Prop :=
  checkedTotal link e data returns ss = ok (some (wide e.initial_credits))

def balance (s : CreditIngressState) : Nat :=
  s.occupancy_units.val + s.pending_return_units.val

def sumLink (link : U64) : List CreditIngressState → Nat
  | [] => 0
  | s :: ss => (if s.controlled_link = link then balance s else 0) + sumLink link ss

def total (link : U64) (e : CreditEgressState) (data returns : U128)
    (ss : List CreditIngressState) : Nat :=
  e.available_credits.val + data.val + sumLink link ss + returns.val

def Captures (r : Result (Option U128)) (n : Nat) : Prop :=
  if n ≤ U128.max then ∃ x, r = ok (some x) ∧ x.val = n else r = ok none

theorem checked_add_exact (x y : U128) :
    Captures (ok (U128.checked_add x y)) (x.val + y.val) := by
  have spec := U128.checked_add_bv_spec x y
  cases h : U128.checked_add x y with
  | none =>
    rw [h] at spec
    rw [Captures, ite_eq_right (by omega)]
  | some z =>
    rw [h] at spec
    rw [Captures, ite_eq_left spec.1]
    exact ⟨z, rfl, spec.2.1⟩

private theorem Captures.chain {r : Result (Option U128)} {k n : Nat}
    {f : U128 → Result (Option U128)} (first : Captures r k)
    (second : ∀ x, Captures (f x) (x.val + n)) :
    Captures (CreditReturnProof.chain r f) (k + n) := by
  unfold Captures at first
  split at first
  · obtain ⟨x, hx, rfl⟩ := first
    simpa [CreditReturnProof.chain, hx] using second x
  · rw [Captures, ite_eq_right (by omega), first]
    simp [CreditReturnProof.chain]

theorem addIngress_exact (s : CreditIngressState) (acc : U128) :
    Captures (addIngress s acc) (acc.val + balance s) := by
  rw [addIngress, balance, ← Nat.add_assoc]
  apply Captures.chain
  · simpa only [wide, core.convert.num.FromU128U64.from_val_eq] using
      checked_add_exact acc (wide s.occupancy_units)
  · intro x
    simp only [addPending, closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once,
      lift, bind_ok]
    simpa only [wide, core.convert.num.FromU128U64.from_val_eq] using
      checked_add_exact x (wide s.pending_return_units)

theorem downstream_exact (link : U64) (ss : List CreditIngressState) (acc : U128) :
    Captures (downstream link ss acc) (acc.val + sumLink link ss) := by
  induction ss generalizing acc with
  | nil =>
    have bound : acc.val ≤ U128.max := by rw [U128.max_eq]; exact U128.le_max acc
    simp [downstream, sumLink, Captures, bound]
  | cons s ss ih =>
    simp only [downstream, sumLink]
    split
    · rw [← Nat.add_assoc]
      exact (addIngress_exact s acc).chain ih
    · simpa using ih acc

/-- Includes malformed states whose aggregate exceeds u128. -/
theorem checkedTotal_exact (link : U64) (e : CreditEgressState) (data returns : U128)
    (ss : List CreditIngressState) :
    Captures (checkedTotal link e data returns ss) (total link e data returns ss) := by
  have down := downstream_exact link ss 0#u128
  rw [show (0#u128).val = 0 from rfl, Nat.zero_add] at down
  rw [checkedTotal, total, show e.available_credits.val + data.val + sumLink link ss +
    returns.val = sumLink link ss + (e.available_credits.val + data.val + returns.val) by omega]
  apply down.chain
  intro d
  rw [show d.val + (e.available_credits.val + data.val + returns.val) =
    e.available_credits.val + data.val + d.val + returns.val by omega]
  apply Captures.chain
  · apply Captures.chain
    · simpa only [wide, core.convert.num.FromU128U64.from_val_eq] using
        checked_add_exact (wide e.available_credits) data
    · exact fun x => checked_add_exact x d
  · exact fun x => checked_add_exact x returns

theorem accepts_iff (link : U64) (e : CreditEgressState) (data returns : U128)
    (ss : List CreditIngressState) :
    Accepts link e data returns ss ↔ total link e data returns ss = e.initial_credits.val := by
  have spec := checkedTotal_exact link e data returns ss
  unfold Captures at spec
  unfold Accepts
  split at spec
  · obtain ⟨x, hx, hv⟩ := spec
    simp [hx, UScalar.eq_equiv, wide, core.convert.num.FromU128U64.from_val_eq, hv]
  · have bound : e.initial_credits.val ≤ U128.max := by
      rw [U128.max_eq]
      have := U64.le_max e.initial_credits
      omega
    simp [spec]
    omega

end CreditReturnProof
