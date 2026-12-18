import Proof.CreditReturn.Step

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar

/-- Projection of a queue entry to its computed incoming link and packet size.
    The route lookup, ownership check and traversal of the deque are external
    to this calculation. -/
abbrev Entry := Option U64 × U64

/-- Checked occupancy loop of validate.rs:2062–2084, composed in Lean from
    the extracted unit calculation and the u64 checked addition. -/
def countWaiting (s : CreditIngressState) : List Entry → U64 → Result (Option U64)
  | [], acc => ok (some acc)
  | (incoming, bytes) :: xs, acc => do
    if incoming = some s.controlled_link then
      let n ← s.packet_units bytes
      match U64.checked_add acc n with
      | none => ok none
      | some a => countWaiting s xs a
    else countWaiting s xs acc

def waiting (link unit : U64) : List Entry → Nat
  | [] => 0
  | (incoming, bytes) :: xs =>
    (if incoming = some link then DaysExecutor.ceilDiv bytes.val unit.val else 0) +
      waiting link unit xs

def Queued (s : CreditIngressState) (xs : List Entry) : Prop :=
  countWaiting s xs 0#u64 = ok (some s.occupancy_units)

theorem countWaiting_iff (s : CreditIngressState) (xs : List Entry) (acc result : U64) :
    countWaiting s xs acc = ok (some result) ↔
      (∀ x ∈ xs, x.1 = some s.controlled_link → ¬ (x.2.val ≠ 0 ∧ s.unit_bytes.val = 0)) ∧
      result.val = acc.val + waiting s.controlled_link s.unit_bytes xs := by
  induction xs generalizing acc with
  | nil =>
    simp [countWaiting, waiting, UScalar.eq_equiv]
    exact eq_comm
  | cons pair xs ih =>
    rcases pair with ⟨incoming, bytes⟩
    by_cases matchLink : incoming = some s.controlled_link
    · have count := units_refines s bytes
      unfold QueueCreditProof.Refines at count
      simp only [countWaiting, waiting, List.forall_mem_cons, matchLink, ite_true,
        true_implies]
      split at count
      · rename_i bad
        simp [bad, count]
      rename_i good
      obtain ⟨u, hu, hv, _⟩ := count
      simp only [hu, bind_ok, good, not_false_eq_true, true_and]
      have spec := U64.checked_add_bv_spec acc u
      cases ha : U64.checked_add acc u with
      | none =>
        rw [ha] at spec
        have bound : result.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max result
        simp
        omega
      | some a =>
        rw [ha] at spec
        rw [ih, spec.2.1, hv, Nat.add_assoc]
    · simp [countWaiting, waiting, matchLink, ih]

theorem queued_iff (s : CreditIngressState) (xs : List Entry) :
    Queued s xs ↔
      (∀ x ∈ xs, x.1 = some s.controlled_link → ¬ (x.2.val ≠ 0 ∧ s.unit_bytes.val = 0)) ∧
      s.occupancy_units.val = waiting s.controlled_link s.unit_bytes xs := by
  rw [Queued, countWaiting_iff, show (0#u64).val = 0 from rfl, Nat.zero_add]

theorem waiting_append (link unit : U64) (pre rest : List Entry) :
    waiting link unit (pre ++ rest) = waiting link unit pre + waiting link unit rest := by
  induction pre with
  | nil => simp [waiting]
  | cons pair _ ih =>
    rcases pair with ⟨_, _⟩
    simp [waiting, ih, Nat.add_assoc]

/-- Removing any one matching packet accounts for exactly its unit cost.
    The last conjunct suffices to recheck any proposed post-state. -/
theorem queued_packet (s : CreditIngressState) (bytes : U64) (pre rest : List Entry)
    (queued : Queued s (pre ++ (some s.controlled_link, bytes) :: rest)) :
    ¬ (bytes.val ≠ 0 ∧ s.unit_bytes.val = 0) ∧ cost s bytes ≤ s.occupancy_units.val ∧
    ∀ t : CreditIngressState, t.controlled_link = s.controlled_link → t.unit_bytes = s.unit_bytes →
      t.occupancy_units.val + cost s bytes = s.occupancy_units.val → Queued t (pre ++ rest) := by
  rw [queued_iff, waiting_append, waiting, ite_eq_left rfl] at queued
  obtain ⟨defined, eq⟩ := queued
  simp only [List.forall_mem_append, List.forall_mem_cons, true_implies] at defined
  unfold cost
  refine ⟨defined.2.1, by omega, ?_⟩
  intro t link unit occupancy
  rw [queued_iff, link, unit, waiting_append, List.forall_mem_append]
  exact ⟨⟨defined.1, defined.2.2⟩, by omega⟩

end CreditReturnProof
