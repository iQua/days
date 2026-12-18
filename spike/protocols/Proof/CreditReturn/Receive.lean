import Proof.CreditReturn.Debit
import Proof.CreditReturn.Occupancy

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar
open RustCreditReturn.scalar.TransitionState.switch_credit_remote_arrival

abbrev testArrival :=
  closure_2.Insts.CoreOpsFunctionFnMutTupleShared4Mut2CreditIngressStateBool.call_mut

/-- The independently extracted ingress predicates at scalar.rs:3587
    and :7646 test the same link and preserve the captured Option. -/
theorem selectors_agree (incoming : Option U64) (s : CreditIngressState) :
    testArrival incoming s = testIngress incoming s := by
  rfl

/-- Projection to one tracker of the inline update after a successful
    queue admission at scalar.rs:3584–3594. Invokes the actual arrival
    predicate and packet_units, then the checked u64 addition. -/
def receive (incoming : Option U64) (node bytes : U64) (s : CreditIngressState) :
    Result (core.result.Result CreditIngressState ExecutionError) := do
  let (found, _) ← testArrival incoming s
  if found then
    let n ← s.packet_units bytes
    match U64.checked_add s.occupancy_units n with
    | none => ok (.Err (.CounterOverflow node))
    | some a => ok (.Ok {s with occupancy_units := a})
  else ok (.Ok s)

theorem receive_exact (incoming : Option U64) (node bytes : U64) (s : CreditIngressState) :
    let run := receive incoming node bytes s
    if some s.controlled_link ≠ incoming then run = ok (.Ok s)
    else if bytes.val ≠ 0 ∧ s.unit_bytes.val = 0 then run = fail .divisionByZero
    else if U64.max < s.occupancy_units.val + cost s bytes then
      run = ok (.Err (.CounterOverflow node))
    else ∃ a : U64, a.val = s.occupancy_units.val + cost s bytes ∧
      run = ok (.Ok {s with occupancy_units := a}) := by
  have count := units_refines s bytes
  unfold QueueCreditProof.Refines at count
  dsimp only
  split
  · rename_i miss
    simp [receive, selectors_agree, testIngress_exact, miss]
  rename_i hit
  have eq := not_ne_iff.mp hit
  subst incoming
  split at count
  · rw [ite_eq_left (by assumption)]
    simp [receive, selectors_agree, testIngress_exact, count]
  rw [ite_eq_right (by assumption)]
  obtain ⟨n, hn, hv, _⟩ := count
  change n.val = cost s bytes at hv
  have spec := U64.checked_add_bv_spec s.occupancy_units n
  cases add : U64.checked_add s.occupancy_units n with
  | none =>
    rw [add] at spec
    rw [ite_eq_left (by omega)]
    simp [receive, selectors_agree, testIngress_exact, hn, add]
  | some a =>
    rw [add] at spec
    rw [ite_eq_right (by omega)]
    exact ⟨a, by omega, by simp [receive, selectors_agree, testIngress_exact, hn, add]⟩

/-- For a resolved, admitted tracker, use the egress units already in
    flight. Equal unit sizes are required at validate.rs:1990–1993. -/
theorem receive_preserves (node bytes n : U64) (s : CreditIngressState)
    (e : CreditEgressState) (data returns rest : U128) (pre tail : List CreditIngressState)
    (valid : Accepts s.controlled_link e data returns (pre ++ s :: tail))
    (same : e.unit_bytes = s.unit_bytes)
    (packet : e.packet_units bytes = ok n) (counted : data.val = rest.val + n.val) :
    ∃ a : U64, a.val = s.occupancy_units.val + n.val ∧
      receive (some s.controlled_link) node bytes s = ok (.Ok {s with occupancy_units := a}) ∧
      Accepts s.controlled_link e rest returns (pre ++ {s with occupancy_units := a} :: tail) := by
  rw [units_agree e s bytes same] at packet
  rw [accepts_iff, total, sumLink_append, sumLink, ite_eq_left rfl, balance] at valid
  have bound : e.initial_credits.val ≤ U64.max := by
    rw [U64.max_eq]
    exact U64.le_max e.initial_credits
  have spec := U64.checked_add_bv_spec s.occupancy_units n
  cases add : U64.checked_add s.occupancy_units n with
  | none => rw [add] at spec; omega
  | some a =>
    rw [add] at spec
    refine ⟨a, spec.2.1, ?_, ?_⟩
    · simp [receive, selectors_agree, testIngress_exact, packet, add]
    · rw [accepts_iff, total, sumLink_append, sumLink, ite_eq_left rfl, balance]
      dsimp only
      omega

/-- Admission at any position preserves the checked queue-derived count.
    Which position the scheduler selected is immaterial to this sum. -/
theorem receive_queued (node bytes : U64) (s t : CreditIngressState) (pre tail : List Entry)
    (prior : Queued s (pre ++ tail))
    (run : receive (some s.controlled_link) node bytes s = ok (.Ok t)) :
    Queued t (pre ++ (some s.controlled_link, bytes) :: tail) := by
  have step := receive_exact (some s.controlled_link) node bytes s
  dsimp only at step
  rw [ite_eq_right (not_not.mpr rfl)] at step
  split at step
  · simp [run] at step
  rename_i good
  split at step
  · simp [run] at step
  obtain ⟨a, ha, eq⟩ := step
  rw [run, ok.injEq, core.result.Result.Ok.injEq] at eq
  subst t
  rw [queued_iff, waiting_append, List.forall_mem_append] at prior
  simp only [queued_iff, waiting_append, List.forall_mem_append, List.forall_mem_cons,
    waiting, ite_true, true_implies]
  unfold cost at ha
  exact ⟨⟨prior.1.1, good, prior.1.2⟩, by omega⟩

end CreditReturnProof
