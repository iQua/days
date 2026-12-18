import Proof.CreditReturn.Scan
import Proof.CreditReturn.Receive
import Proof.CreditReturn.Arrival

/-! Supplemental arithmetic for a single credited link. The parent handlers,
    queue scheduling, route lookup, event creation and map traversals are
    outside this result. The inline compositions are specified in the
    imported modules. -/

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar
open RustCreditReturn.model

/-- A selected queue entry and a local first match suffice. The global
    validation list can contain further trackers of the same link in
    any positions. Both the checked occupancy and the per-link validator
    equation hold after releasing the selected packet. -/
theorem dequeue_preserves (flow bytes node : U64) (s : CreditIngressState)
    (e : CreditEgressState) (data returns : U128)
    (earlier later pre tail : List CreditIngressState) (before after : List Entry)
    (first : ∀ a ∈ earlier, a.controlled_link ≠ s.controlled_link)
    (queued : Queued s (before ++ (some s.controlled_link, bytes) :: after))
    (valid : Accepts s.controlled_link e data returns (pre ++ s :: tail)) :
    ∃ p t next,
      release flow bytes node s = ok (.Ok p, t) ∧
      scan flow bytes node (some s.controlled_link) (earlier ++ s :: later) =
        ok (.Ok p, earlier ++ t :: later) ∧
      Released s flow (cost s bytes) p t ∧ Queued t (before ++ after) ∧
      returns + wide (sentOn s.controlled_link p) = ok next ∧
      Accepts s.controlled_link e data next (pre ++ t :: tail) := by
  obtain ⟨defined, enough, recount⟩ := queued_packet s bytes before after queued
  obtain ⟨p, t, run⟩ := release_safe flow bytes node s e data returns pre tail valid defined enough
  obtain ⟨next, add, _, conserved⟩ :=
    release_preserves flow bytes node s.controlled_link s t p e data returns pre tail valid run
  have post := release_spec flow bytes node s p t run
  obtain ⟨link, unit, _, occupancy, _⟩ := post.account
  exact ⟨p, t, next, run, scan_first flow bytes node earlier later s t _ first run,
    post, recount t link unit occupancy, add, conserved⟩

/-- Compose the return path on a resolved credit egress. With no plan
    there is no incoming frame or resulting update. -/
def settle (kind : NodeKind) (source : U64) (e : CreditEgressState) :
    Option CreditReturnPlan → Result (core.result.Result CreditEgressState ExecutionError)
  | none => ok (.Ok e)
  | some p => restore kind source e p.header

theorem settle_preserves (kind : NodeKind) (source target flow bytes : U64)
    (s t : CreditIngressState) (p : Option CreditReturnPlan) (e : CreditEgressState)
    (data returns : U128) (pre tail : List CreditIngressState)
    (valid : Accepts s.controlled_link e data returns (pre ++ s :: tail))
    (run : release flow bytes target s = ok (.Ok p, t))
    (positive : p.isSome → bytes.val ≠ 0 ∨ s.pending_return_units.val ≠ 0) :
    ∃ updated : U64, updated.val = e.available_credits.val + sent p ∧
      settle kind source e p = ok (.Ok {e with available_credits := updated}) ∧
      Accepts s.controlled_link {e with available_credits := updated} data returns
        (pre ++ t :: tail) := by
  obtain ⟨next, _, count, conserved⟩ :=
    release_preserves flow bytes target s.controlled_link s t p e data returns pre tail valid run
  cases p with
  | none =>
    have same : next = returns := by
      rw [UScalar.eq_equiv]
      simpa [sentOn, show (0#u64).val = 0 from rfl] using count
    subst next
    exact ⟨e.available_credits, rfl, rfl, conserved⟩
  | some q =>
    obtain ⟨_, _, link, _, zero⟩ := planned_frame flow bytes target s t q run
    have nonzero : 0 < q.header.credits.val := by
      specialize positive rfl
      omega
    simp [sentOn, link] at count
    rw [← link] at conserved
    obtain ⟨updated, hv, result, valid'⟩ :=
      restore_preserves kind source e q.header data next returns _ conserved count nonzero
    rw [link] at valid'
    exact ⟨updated, hv, result, valid'⟩

/-- Compose one debit, the matching admitted arrival, release of that
    packet and any resulting return, without intervening balance changes.
    The packet must fit. The last hypothesis excludes only a zero-credit
    flush, when both bytes and prior pending are zero and the coalescing
    threshold or the prior occupancy is zero. The calculation is conditional
    on those selections and deliveries. -/
theorem credit_cycle (kind : NodeKind) (source target flow bytes : U64)
    (s : CreditIngressState) (e : CreditEgressState)
    (data returns : U128) (pre tail : List CreditIngressState)
    (valid : Accepts s.controlled_link e data returns (pre ++ s :: tail))
    (same : e.unit_bytes = s.unit_bytes)
    (fits : bytes.val ≤ e.unit_bytes.val * e.available_credits.val)
    (positive : bytes.val ≠ 0 ∨ s.pending_return_units.val ≠ 0 ∨
      (0 < s.coalesce_units.val ∧ 0 < s.occupancy_units.val)) :
    ∃ (n a o final : U64) (p : Option CreditReturnPlan) (t : CreditIngressState),
      e.packet_units bytes = ok n ∧
      debit kind source bytes e = ok (.Ok (some {e with available_credits := a})) ∧
      receive (some s.controlled_link) target bytes s = ok (.Ok {s with occupancy_units := o}) ∧
      release flow bytes target {s with occupancy_units := o} = ok (.Ok p, t) ∧
      settle kind source {e with available_credits := a} p =
        ok (.Ok {e with available_credits := final}) ∧
      t.occupancy_units = s.occupancy_units ∧
      (p.isSome ↔ s.coalesce_units.val ≤ s.pending_return_units.val + n.val ∨
        s.occupancy_units.val = 0) ∧
      final.val + t.pending_return_units.val = e.available_credits.val + s.pending_return_units.val ∧
      Accepts s.controlled_link {e with available_credits := final} data returns
        (pre ++ t :: tail) := by
  obtain ⟨n, a, next, packet, sub, debited, _, added, transit⟩ :=
    debit_preserves kind source s.controlled_link bytes e data returns _ valid fits
  let debitedState := {e with available_credits := a}
  obtain ⟨o, ho, received, occupied⟩ :=
    receive_preserves target bytes n s debitedState next returns data pre tail
      transit same packet added
  let candidate := {s with occupancy_units := o}
  have defined : ¬ (bytes.val ≠ 0 ∧ candidate.unit_bytes.val = 0) := by
    rintro ⟨nonempty, zero⟩
    change s.unit_bytes.val = 0 at zero
    rw [same, zero, Nat.zero_mul] at fits
    omega
  have count := units_refines candidate bytes
  rw [QueueCreditProof.Refines, ite_eq_right defined] at count
  obtain ⟨u, hu, hv, grant⟩ := count
  have actual : candidate.packet_units bytes = ok n :=
    (units_agree e candidate bytes same).symm.trans packet
  rw [actual, ok.injEq] at hu
  subst u
  change n.val = cost candidate bytes at hv
  have enough : cost candidate bytes ≤ candidate.occupancy_units.val := by
    rw [← hv]
    change n.val ≤ o.val
    omega
  obtain ⟨p, t, run⟩ := release_safe flow bytes target candidate debitedState data returns
    pre tail occupied defined enough
  obtain ⟨_, _, _, occ, pending, issued, _⟩ :=
    (release_spec flow bytes target candidate p t run).account
  rw [← hv] at occ pending issued
  simp only [candidate, flush] at occ pending issued
  have nonzero : p.isSome → bytes.val ≠ 0 ∨ candidate.pending_return_units.val ≠ 0 := by
    intro sentFrame
    have := issued.mp sentFrame
    specialize grant 0
    rw [Nat.mul_zero] at grant
    change bytes.val ≠ 0 ∨ s.pending_return_units.val ≠ 0
    omega
  obtain ⟨final, updated, settled, conserved⟩ :=
    settle_preserves kind source target flow bytes candidate t p debitedState data returns pre tail
      occupied run nonzero
  change final.val = a.val + sent p at updated
  refine ⟨n, a, o, final, p, t, packet, debited, received, run, settled, ?_, ?_, ?_, conserved⟩
  · rw [UScalar.eq_equiv]
    omega
  · rw [issued]
    omega
  · omega

end CreditReturnProof
