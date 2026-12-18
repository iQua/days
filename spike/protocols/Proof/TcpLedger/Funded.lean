import Proof.TcpLedger.Resources

namespace TcpSendProof

open Aeneas.Std Result RustTcp.tcp TcpLedgerProof
open LeanGuard.Days.Transport LeanGuard.Shared.Witness
open private Flow Flow.state Flow.ledger send from LeanGuard.Days.TcpWitness

theorem fresh_plan (r : Request) (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val)
    (x : SenderWords) (fill : Bool) (capacity : Capacity r x none fill) :
    ∃ ts z, Plan r x none fill ts z := by
  cases fill with
  | false => exact ⟨_, _, .idle x⟩
  | true =>
    have spec := offer_refines r x internal mtu
    split at spec
    · exact ⟨_, _, .full spec⟩
    next nonzero =>
      obtain ⟨n, call, eq⟩ := spec
      have pos : 0 < n.val := by omega
      obtain ⟨y, step, remaining⟩ := (capacity_fresh eq pos).mp capacity
      have seq := (checked_iff _ _ _).mp step.2.1
      have limit : n.val ≤ r.total.val - x.next.val := eq ▸ (amount_le _ _ _).1
      have lt : r.total.val - y.next.val < r.total.val - x.next.val := by omega
      obtain ⟨ts, z, tail⟩ := fresh_plan r internal mtu y (continueFill r) remaining
      obtain ⟨⟨phase, read, _⟩, _⟩ := TcpProof.getters_refine r.control r.mss internal
      rw [← phase_iff r phase internal read] at tail
      exact ⟨_, _, .fresh call step read tail⟩
termination_by r.total.val - x.next.val
decreasing_by exact lt

theorem plan_iff (r : Request) (x : SenderWords) (retry : Option U64) (fill : Bool)
    (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val) :
    (∃ ts z, Plan r x retry fill ts z) ↔ Capacity r x retry fill := by
  constructor
  · rintro ⟨ts, z, plan⟩
    induction plan with
    | idle x => exact zero_capacity _ _ _ (by simp)
    | full stop => exact zero_capacity _ _ _ fun _ => (stop_iff _ _ internal mtu).mp stop
    | retry alloc _ ih => exact (capacity_retry _ _ _ _).mpr ⟨_, _, alloc, ih⟩
    | fresh call add read _ ih =>
      obtain ⟨eq, pos⟩ := (offer_iff _ _ _ internal mtu).mp call
      rw [phase_iff _ _ internal read] at ih
      exact (capacity_fresh eq pos).mpr ⟨_, add, ih⟩
  · cases retry with
    | none => exact fresh_plan r internal mtu x fill
    | some n =>
      intro capacity
      obtain ⟨id, c, alloc, room⟩ := (capacity_retry _ _ _ _).mp capacity
      obtain ⟨ts, z, tail⟩ := fresh_plan r internal mtu _ fill room
      exact ⟨_, _, .retry alloc tail⟩

theorem demand_le (r : Request) (next flight : Nat) (fill : Bool) :
    let k := demand r next flight fill
    k.1 ≤ k.2 ∧ k.2 ≤ r.total.val - next := by
  rw [demand]
  dsimp only
  split
  next h =>
    let n := amount r next flight
    have bound := (amount_le r next flight).1
    have lt : r.total.val - (next + n) < r.total.val - next := by unfold n; omega
    have smaller := demand_le r (next + n) (flight + n) (continueFill r)
    dsimp only [n] at smaller ⊢
    omega
  · exact ⟨le_rfl, Nat.zero_le _⟩
termination_by r.total.val - next
decreasing_by exact lt

theorem capacity_aligned (r : Request) (x : SenderWords) (retry : Option U64)
    (fill : Bool) (f : Flow) (sync : Aligned r x f) :
    Capacity r x retry fill ↔
      let k := demand r x.next.val x.flight.val fill
      NeedIds r x.cursor.val (k.1 + retry.toList.length) ∧ x.packets.val + k.1 ≤ U64.max := by
  obtain ⟨_, _, _, _, _, bytes, _, _, flight⟩ := sync
  obtain ⟨_, bound⟩ := demand_le r x.next.val x.flight.val fill
  have ht := U64.le_max r.total
  have hn := U64.le_max x.next
  rw [← U64.max_eq] at ht hn
  unfold Capacity
  dsimp only
  rw [bytes, flight] at *
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by omega, by omega, by omega⟩⟩

/-- If every previously counted fresh packet accounts for at least one
    byte, only allocation can prevent the burst from being constructed. -/
theorem allocated_iff (r : Request) (x : SenderWords) (retry : Option U64) (fill : Bool)
    (src : Source) (f : Flow) (config : Matching r src) (sync : Aligned r x f)
    (physical : x.packets.val ≤ x.next.val) :
    (∃ ts z, Plan r x retry fill ts z) ↔
    NeedIds r x.cursor.val ((demand r x.next.val x.flight.val fill).1 + retry.toList.length) := by
  rw [plan_iff _ _ _ _ config.1 config.2.1, capacity_aligned _ _ _ _ f sync]
  obtain ⟨count, bound⟩ := demand_le r x.next.val x.flight.val fill
  have ht := U64.le_max r.total
  have hn := U64.le_max x.next
  rw [← U64.max_eq] at ht hn
  exact and_iff_left (by omega)

theorem constructed_send (r : Request) (x : SenderWords) (retry : Option U64) (fill : Bool)
    (stamp : Stamp) (src : Source) (f : Flow) (config : Matching r src) (sync : Aligned r x f)
    (stored : RetryAt r f retry) (bank : Bank) (order : Ordered bank)
    (paired : Paired represents (atFlow bank r.flow) (Flow.ledger f).toList)
    (ready : Ready src (Flow.state f) (Flow.ledger f)) :
    (∃ ts z g out, Plan r x retry fill ts z ∧
      send src r.now.val f (ts.map (packet r stamp)) retry.isSome fill = .ok g ∧
      Complete r z g ∧ Retained f g ∧ Seeds bank (ts.map (descriptor r)) out ∧ Ordered out ∧
      Paired represents (atFlow out r.flow) (Flow.ledger g).toList ∧
      Ready src (Flow.state g) (Flow.ledger g) ∧
      ∀ other, other ≠ r.flow → atFlow out other = atFlow bank other) ↔
      Capacity r x retry fill := by
  rw [← plan_iff _ _ _ _ config.1 config.2.1]
  constructor
  · rintro ⟨ts, z, _, _, plan, _⟩
    exact ⟨ts, z, plan⟩
  · rintro ⟨ts, z, plan⟩
    obtain ⟨g, out, result⟩ := send_and_seed stamp config sync stored plan bank order paired ready
    exact ⟨ts, z, g, out, plan, result⟩

end TcpSendProof
