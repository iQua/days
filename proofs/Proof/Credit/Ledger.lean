import Proof.Credit.Spec

/-! Accounting at the cut between an LP and its channels. No equalities
between the pre- and post-state of different events are assumed. -/

namespace CreditSpec

theorem initial_conserved (g : Grant) : (initial g).conserved g := by
  simp [Ledger.conserved, initial, Ledger.total]

theorem send_conserved {g : Grant} {s : Ledger} {n : Nat} (before : s.conserved g)
    (grant : n ≤ s.free) : (s.send n).conserved g := by
  simp only [Ledger.conserved, Ledger.total, Ledger.send] at *
  omega

theorem arrive_conserved {g : Grant} {s : Ledger} {n : Nat} (before : s.conserved g)
    (flight : n ≤ s.forward) : (s.arrive n).conserved g := by
  simp only [Ledger.conserved, Ledger.total, Ledger.arrive] at *
  omega

/-- A service step moves the cost of one packet to the local batch
or returns that cost plus all previously freed units. The rest includes
all siblings sharing the grant, and any older credit messages. -/
theorem release_conserved {g : Grant} {rest : Ledger} {p : Pool} {n : Nat}
    (threshold : Nat) (before : (rest.withPool p).conserved g) (held : n ≤ p.held) :
    let result := p.release threshold n
    ((rest.withPool result.1).issue result.2).conserved g := by
  simp only [Pool.release, Ledger.conserved, Ledger.total, Ledger.withPool, Ledger.issue] at *
  split <;> simp only [Option.getD] <;> omega

theorem receive_conserved {g : Grant} {s : Ledger} {n : Nat} (before : s.conserved g)
    (flight : n ≤ s.returning) : (s.receive n).conserved g := by
  simp only [Ledger.conserved, Ledger.total, Ledger.receive] at *
  omega

theorem inventory_zero (g : Grant) (pools : List Pool)
    (empty : ∀ p ∈ pools, p = ⟨0, 0⟩) :
    inventory g.quantum g.units [] pools [] = initial g := by
  induction pools with
  | nil => rfl
  | cons p ps ih =>
    have e := ih (fun q h => empty q (by simp [h]))
    rw [empty p (by simp)]
    simpa [inventory] using e

/-- Decomposing the physical inventory singles out exactly one queue. -/
theorem inventory_pool (q free : Nat) (data : List Nat) (left right : List Pool)
    (p : Pool) (returns : List Nat) :
    inventory q free data (left ++ p :: right) returns =
      (inventory q free data (left ++ right) returns).withPool p := by
  simp [inventory, Ledger.withPool, List.sum_append, Nat.add_comm, Nat.add_left_comm]

/-- Debit puts the packet on the forward channel immediately, even
while the service slot is occupied by the same payload. -/
theorem inventory_send (q free bytes : Nat) (data : List Nat) (pools : List Pool)
    (returns : List Nat) :
    inventory q (free - cost q bytes) (bytes :: data) pools returns =
      (inventory q free data pools returns).send (cost q bytes) := by
  simp [inventory, Ledger.send, Nat.add_comm]

theorem inventory_arrive (q free bytes : Nat) (data : List Nat) (pools : List Pool)
    (p : Pool) (returns : List Nat) :
    inventory q free data (p.accept (cost q bytes) :: pools) returns =
      (inventory q free (bytes :: data) (p :: pools) returns).arrive (cost q bytes) := by
  simp [inventory, Ledger.arrive, Pool.accept, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem inventory_issue (q free : Nat) (data : List Nat) (pools : List Pool)
    (returns : List Nat) (amount : Option Nat) :
    inventory q free data pools (amount.toList ++ returns) =
      (inventory q free data pools returns).issue amount := by
  cases amount <;> simp [inventory, Ledger.issue, Nat.add_comm]

theorem inventory_receive (q free amount : Nat) (data : List Nat) (pools : List Pool)
    (returns : List Nat) :
    inventory q (free + amount) data pools returns =
      (inventory q free data pools (amount :: returns)).receive amount := by
  simp [inventory, Ledger.receive]

/-- The two local counter updates cannot overflow an admitted link.
The upper bound is on their *sum*, including any unfinished batch. -/
theorem tracker_bound {rest : Ledger} {p : Pool} {g : Grant}
    (whole : (rest.withPool p).conserved g) :
    p.held + p.owed + rest.forward ≤ g.units ∧ rest.free + rest.returning ≤ g.units := by
  simp only [Ledger.conserved, Ledger.total, Ledger.withPool] at whole
  omega

theorem refund_of_conserved {s : Ledger} {g : Grant} {amount : Nat}
    (link : Nat) (whole : s.conserved g) (positive : 0 < amount) (flight : amount ≤ s.returning) :
    refund g link link s.free amount = some (s.receive amount).free := by
  simp only [Ledger.conserved, Ledger.total] at whole
  simp [refund, Ledger.receive, positive, show s.free + amount ≤ g.units by omega]

theorem flush_rule (p : Pool) (threshold n : Nat) (positive : 0 < n) :
    let result := p.release threshold n
    (result.2.isSome ↔ threshold ≤ p.owed + n ∨ p.held ≤ n) ∧
    (∀ amount ∈ result.2, 0 < amount ∧ amount = p.owed + n) ∧
    (result.1.held = 0 → result.1.owed = 0) := by
  simp only [Pool.release]
  split <;> simp <;> omega

end CreditSpec
