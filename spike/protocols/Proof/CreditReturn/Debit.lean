import Proof.CreditReturn.Conservation

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar
open RustCreditReturn.model

theorem egress_units_refines (e : CreditEgressState) (bytes : U64) :
    QueueCreditProof.Refines (e.packet_units bytes) bytes.val e.unit_bytes.val := by
  exact QueueCreditProof.egress_packet_units_refines
    ⟨e.available_credits, e.initial_credits, e.unit_bytes⟩ bytes

theorem units_agree (e : CreditEgressState) (s : CreditIngressState) (bytes : U64)
    (same : e.unit_bytes = s.unit_bytes) :
    e.packet_units bytes = s.packet_units bytes := by
  simp only [CreditEgressState.packet_units, CreditIngressState.packet_units,
    CreditEgressState.packet_units_loop, CreditIngressState.packet_units_loop, same]

/-- Inline arithmetic for a resolved credit egress and selected packet at
    scalar.rs:3028–3032 and :7603–7609. Host selection precedes its checked
    subtraction. A switch with insufficient credit parks without a debit.
    The return value projects a debit to Some and a parked switch to None. -/
def debit (kind : NodeKind) (node bytes : U64) (e : CreditEgressState) :
    Result (core.result.Result (Option CreditEgressState) ExecutionError) := do
  let n ← e.packet_units bytes
  match kind with
  | .Host =>
    match U64.checked_sub e.available_credits n with
    | none => ok (.Err (.InvalidSchedulerState node))
    | some a => ok (.Ok (some {e with available_credits := a}))
  | .Switch =>
    if e.available_credits < n then ok (.Ok none)
    else
      let a ← e.available_credits - n
      ok (.Ok (some {e with available_credits := a}))

theorem debit_exact (kind : NodeKind) (node bytes : U64) (e : CreditEgressState) :
    let run := debit kind node bytes e
    if bytes.val ≠ 0 ∧ e.unit_bytes.val = 0 then run = fail .divisionByZero
    else if e.unit_bytes.val * e.available_credits.val < bytes.val then
      match kind with
      | .Host => run = ok (.Err (.InvalidSchedulerState node))
      | .Switch => run = ok (.Ok none)
    else ∃ n a : U64, e.packet_units bytes = ok n ∧
      a.val + n.val = e.available_credits.val ∧
      run = ok (.Ok (some {e with available_credits := a})) := by
  have count := egress_units_refines e bytes
  unfold QueueCreditProof.Refines at count
  dsimp only
  split at count
  · rw [ite_eq_left (by assumption)]
    simp [debit, count]
  rw [ite_eq_right (by assumption)]
  obtain ⟨n, hn, _, budget⟩ := count
  specialize budget e.available_credits.val
  have spec := U64.checked_sub_bv_spec e.available_credits n
  split
  · cases kind with
    | Host =>
      cases sub : U64.checked_sub e.available_credits n with
      | none => simp [debit, hn, sub]
      | some a => rw [sub] at spec; omega
    | Switch =>
      have short : e.available_credits.val < n.val := by omega
      simp [debit, hn, short]
  · have enough : n.val ≤ e.available_credits.val := by omega
    cases kind with
    | Host =>
      cases sub : U64.checked_sub e.available_credits n with
      | none => rw [sub] at spec; omega
      | some a =>
        rw [sub] at spec
        exact ⟨n, a, hn, by omega, by simp [debit, hn, sub]⟩
    | Switch =>
      obtain ⟨a, ha, hv, _⟩ := Protocols.success (U64.sub_spec enough)
      refine ⟨n, a, hn, by omega, ?_⟩
      simp [debit, hn, UScalar.lt_equiv, Nat.not_lt_of_le enough, ha]

/-- Post a successful debit to the data-in-flight sum using the u128
    operation of validate.rs:7530–7539. The byte budget alone suffices
    for the debit, even for zero-size packets or an empty pool. -/
theorem debit_preserves (kind : NodeKind) (node link bytes : U64)
    (e : CreditEgressState) (data returns : U128) (ss : List CreditIngressState)
    (valid : Accepts link e data returns ss)
    (fits : bytes.val ≤ e.unit_bytes.val * e.available_credits.val) :
    ∃ (n a : U64) (next : U128), e.packet_units bytes = ok n ∧
      a.val + n.val = e.available_credits.val ∧
      debit kind node bytes e = ok (.Ok (some {e with available_credits := a})) ∧
      data + wide n = ok next ∧ next.val = data.val + n.val ∧
      Accepts link {e with available_credits := a} next returns ss := by
  have defined : ¬ (bytes.val ≠ 0 ∧ e.unit_bytes.val = 0) := by
    rintro ⟨positive, zero⟩
    rw [zero, Nat.zero_mul] at fits
    omega
  have run := debit_exact kind node bytes e
  dsimp only at run
  rw [ite_eq_right defined, ite_eq_right (Nat.not_lt_of_le fits)] at run
  obtain ⟨n, a, hn, sub, debitRun⟩ := run
  rw [accepts_iff, total] at valid
  have room : data.val + (wide n).val ≤ U128.max := by
    rw [wide, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    have bound := U64.le_max e.initial_credits
    omega
  obtain ⟨next, add, hv⟩ := Protocols.success (U128.add_spec room)
  rw [wide, core.convert.num.FromU128U64.from_val_eq] at hv
  refine ⟨n, a, next, hn, sub, debitRun, add, hv, ?_⟩
  rw [accepts_iff, total]
  dsimp only
  omega

end CreditReturnProof
