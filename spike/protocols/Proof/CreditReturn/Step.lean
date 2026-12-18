import Proof.CreditReturn.Funs
import Proof.QueueCredit.Result

/-! Supplemental credit-return results. There is no LeanGuard credit transition.
    The predicate and mutation below are the two extracted closures of
    `switch_credit_tx_ready` at scalar.rs:7646 and 7648–7674. -/

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar
open RustCreditReturn.scalar.TransitionState.switch_credit_tx_ready

abbrev testIngress :=
  closure_3.Insts.CoreOpsFunctionFnMutTupleShared4Mut2CreditIngressStateBool.call_mut

open closure_4.Insts.CoreOpsFunctionFnOnceTupleMut2CreditIngressStateResultOptionCreditReturnPlanExecutionError

abbrev release (flow bytes node : U64) (s : CreditIngressState) :=
  call_once (flow, bytes, node) s

theorem testIngress_exact (incoming : Option U64) (s : CreditIngressState) :
    testIngress incoming s = ok (decide (some s.controlled_link = incoming), incoming) := by
  cases incoming <;>
    simp [testIngress, closure_3.Insts.CoreOpsFunctionFnMutTupleShared4Mut2CreditIngressStateBool.call_mut,
      RustCreditReturn.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      RustCreditReturn.core.option.Option.Insts.CoreCmpPartialEqOption.eq_loop,
      RustCreditReturn.event.LinkId.Insts.CoreCmpPartialEqLinkId.eq]

/-- This extraction runs the same unit computation as QueueCredit. -/
theorem units_refines (s : CreditIngressState) (bytes : U64) :
    QueueCreditProof.Refines (s.packet_units bytes) bytes.val s.unit_bytes.val := by
  exact QueueCreditProof.ingress_packet_units_refines
    ⟨s.controlled_link, s.control_channel_index, s.unit_bytes, s.coalesce_units,
      s.occupancy_units, s.pending_return_units⟩ bytes

def cost (s : CreditIngressState) (bytes : U64) : Nat :=
  DaysExecutor.ceilDiv bytes.val s.unit_bytes.val

def plan (s : CreditIngressState) (flow credits : U64) : CreditReturnPlan :=
  ⟨s.control_channel_index, flow, ⟨s.controlled_link, credits⟩⟩

abbrev flush (s : CreditIngressState) (units : Nat) : Prop :=
  s.coalesce_units.val ≤ s.pending_return_units.val + units ∨ s.occupancy_units.val = units

/-- Natural-number account of the plan and the entire post-state, including
    configuration fields and each word of the header. -/
def Released (s : CreditIngressState) (flow : U64) (units : Nat) (p : Option CreditReturnPlan)
    (t : CreditIngressState) : Prop :=
  ∃ o v : U64, o.val + units = s.occupancy_units.val ∧
    v.val = s.pending_return_units.val + units ∧
    (p, t) = if flush s units then
        (some (plan s flow v), {s with occupancy_units := o, pending_return_units := 0#u64})
      else (none, {s with occupancy_units := o, pending_return_units := v})

def Allowed (s : CreditIngressState) (bytes : U64) : Prop :=
  ¬ (bytes.val ≠ 0 ∧ s.unit_bytes.val = 0) ∧ cost s bytes ≤ s.occupancy_units.val ∧
    s.pending_return_units.val + cost s bytes ≤ U64.max

/-- All words. Occupancy is already decremented if the second check fails. -/
theorem release_exact (flow bytes node : U64) (s : CreditIngressState) :
    let run := release flow bytes node s
    let n := cost s bytes
    if bytes.val ≠ 0 ∧ s.unit_bytes.val = 0 then run = fail .divisionByZero
    else if s.occupancy_units.val < n then run = ok (.Err (.CounterOverflow node), s)
    else if U64.max < s.pending_return_units.val + n then
      ∃ o : U64, o.val + n = s.occupancy_units.val ∧
        run = ok (.Err (.CounterOverflow node), {s with occupancy_units := o})
    else ∃ p t, run = ok (.Ok p, t) ∧ Released s flow n p t := by
  have count := units_refines s bytes
  unfold QueueCreditProof.Refines at count
  simp [cost, release, call_once]
  split at count
  · rw [ite_eq_left (by assumption), count]
    simp
  rw [ite_eq_right (by assumption)]
  obtain ⟨u, hu, eq, _⟩ := count
  rw [← eq]
  have sub := U64.checked_sub_bv_spec s.occupancy_units u
  simp only [hu, bind_ok, lift, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, call_once_loop0]
  cases hs : U64.checked_sub s.occupancy_units u with
  | none =>
    simp [hs] at sub
    rw [ite_eq_left (by omega)]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | some o =>
    simp [hs] at sub
    rw [ite_eq_right (by omega)]
    have ho : o.val + u.val = s.occupancy_units.val := by omega
    have add := U64.checked_add_bv_spec s.pending_return_units u
    simp only [bind_ok]
    cases ha : U64.checked_add s.pending_return_units u with
    | none =>
      simp [ha] at add
      rw [ite_eq_left (by omega)]
      refine ⟨o, ho, ?_⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | some v =>
      simp [ha] at add
      rw [ite_eq_right (by omega)]
      have hv : v.val = s.pending_return_units.val + u.val := by omega
      simp only [bind_ok, call_once_loop0_loop0, ge_iff_le, UScalar.le_equiv,
        UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
      split_ifs with big empty <;> simp <;> refine ⟨o, v, ho, hv, ?_⟩
      · rw [ite_eq_left (Or.inl (by omega))]
        rfl
      · rw [ite_eq_left (Or.inr (by omega))]
        rfl
      · rw [ite_eq_right (by unfold flush; omega)]

theorem release_succeeds_iff (flow bytes node : U64) (s : CreditIngressState) :
    (∃ p t, release flow bytes node s = ok (.Ok p, t)) ↔ Allowed s bytes := by
  have run := release_exact flow bytes node s
  dsimp only at run
  unfold Allowed
  split_ifs at run with bad under over
  · simp [run, bad]
  · simp [run, Nat.not_le_of_lt under]
  · obtain ⟨_, _, e⟩ := run
    simp [e, Nat.not_le_of_lt over]
  · obtain ⟨p, t, e, _⟩ := run
    exact iff_of_true ⟨p, t, e⟩ ⟨bad, by omega, by omega⟩

theorem release_spec (flow bytes node : U64) (s : CreditIngressState)
    (p : Option CreditReturnPlan) (t : CreditIngressState)
    (h : release flow bytes node s = ok (.Ok p, t)) :
    Released s flow (cost s bytes) p t := by
  obtain ⟨good, under, over⟩ := (release_succeeds_iff flow bytes node s).mp ⟨p, t, h⟩
  have run := release_exact flow bytes node s
  dsimp only at run
  rw [ite_eq_right good, ite_eq_right (Nat.not_lt_of_le under),
    ite_eq_right (Nat.not_lt_of_le over)] at run
  obtain ⟨p', t', e, post⟩ := run
  rw [h, Result.ok.injEq] at e
  cases e
  exact post

theorem release_iff (flow bytes node : U64) (s : CreditIngressState)
    (p : Option CreditReturnPlan) (t : CreditIngressState) :
    release flow bytes node s = ok (.Ok p, t) ↔
      ¬ (bytes.val ≠ 0 ∧ s.unit_bytes.val = 0) ∧ Released s flow (cost s bytes) p t := by
  constructor
  · intro h
    exact ⟨((release_succeeds_iff flow bytes node s).mp ⟨p, t, h⟩).1,
      release_spec flow bytes node s p t h⟩
  rintro ⟨good, o, v, ho, hv, he⟩
  have bound : v.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max v
  obtain ⟨p', t', run⟩ :=
    (release_succeeds_iff flow bytes node s).mpr ⟨good, by omega, by omega⟩
  obtain ⟨o', v', ho', hv', he'⟩ := release_spec flow bytes node s p' t' run
  have eqo : o' = o := by rw [UScalar.eq_equiv]; omega
  have eqv : v' = v := by rw [UScalar.eq_equiv]; omega
  rw [eqo, eqv, ← he] at he'
  cases he'
  exact run

def sent (p : Option CreditReturnPlan) : Nat :=
  (p.map fun q => q.header.credits.val).getD 0

/-- The two quantities that change are accounted for exactly. The closure
    restores the pending-unit conditions of validate.rs:2085–2099 even
    without assuming the old pending count satisfied them. -/
theorem Released.account {s t : CreditIngressState} {flow : U64} {n : Nat}
    {p : Option CreditReturnPlan} (post : Released s flow n p t) :
    t.controlled_link = s.controlled_link ∧ t.unit_bytes = s.unit_bytes ∧
    t.coalesce_units = s.coalesce_units ∧ t.occupancy_units.val + n = s.occupancy_units.val ∧
    t.pending_return_units.val + sent p = s.pending_return_units.val + n ∧
    (p.isSome ↔ flush s n) ∧
    (0 < s.coalesce_units.val → t.pending_return_units.val < t.coalesce_units.val) ∧
    (t.occupancy_units.val = 0 → t.pending_return_units.val = 0) := by
  obtain ⟨o, v, ho, hv, he⟩ := post
  split at he <;> cases he <;>
    simp [sent, plan, show (0#u64).val = 0 from rfl, flush] <;>
    unfold flush at * <;> omega

/-- A frame planned for a positive-size packet necessarily carries a positive grant.
    A raw zero-byte / zero-pending input is outside this corollary. -/
theorem planned_frame (flow bytes node : U64) (s t : CreditIngressState) (q : CreditReturnPlan)
    (h : release flow bytes node s = ok (.Ok (some q), t)) :
    q.channel_index = s.control_channel_index ∧ q.flow = flow ∧
    q.header.controlled_link = s.controlled_link ∧
    q.header.credits.val = s.pending_return_units.val + cost s bytes ∧
    (q.header.credits.val = 0 ↔ s.pending_return_units.val = 0 ∧ bytes.val = 0) := by
  obtain ⟨good, o, v, _, hv, he⟩ := (release_iff flow bytes node s (some q) t).mp h
  have count := units_refines s bytes
  rw [QueueCreditProof.Refines, ite_eq_right good] at count
  obtain ⟨u, _, hu, grant⟩ := count
  specialize grant 0
  rw [Nat.mul_zero] at grant
  change u.val = cost s bytes at hu
  split at he
  · cases he
    exact ⟨rfl, rfl, rfl, hv, by simp only [plan]; omega⟩
  · cases he

end CreditReturnProof
