import Proof.Credit.Ledger
import Proof.Time.Channel
import Proof.Words

namespace CreditSpec

theorem cost_le {q : Nat} (positive : 0 < q) (bytes n : Nat) :
    cost q bytes ≤ n ↔ bytes ≤ n * q := TimeProof.ceil_le _ _ _ positive

theorem cost_positive {q bytes : Nat} (hq : 0 < q) (hb : 0 < bytes) : 0 < cost q bytes := by
  have h := cost_le hq bytes 0
  simp [Nat.ne_of_gt hb] at h
  omega

/-- Slack belongs to the packet that caused the rounding. No two short
packets can rely on the same last unit of storage. -/
theorem reservation_bounds {q : Nat} (hq : 0 < q) (bytes : Nat) :
    bytes ≤ cost q bytes * q ∧ cost q bytes * q < bytes + q := by
  refine ⟨(cost_le hq _ _).mp le_rfl, ?_⟩
  cases h : cost q bytes with
  | zero => simp [hq]
  | succ k =>
    have smaller : ¬ bytes ≤ k * q := mt (cost_le hq bytes k).mpr (by omega)
    rw [Nat.succ_mul]
    omega

theorem reserved_bounds {q : Nat} (hq : 0 < q) (xs : List Nat) :
    xs.sum ≤ reserved q xs ∧ reserved q xs ≤ xs.sum + xs.length * (q - 1) := by
  unfold reserved
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := reservation_bounds hq x
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem packets_bound {q : Nat} (hq : 0 < q) (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ (xs.map (cost q)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := cost_positive hq (positive x (by simp))
    have := ih (fun y h => positive y (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end CreditSpec

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image CreditSpec

def grant (c : CreditEgressState) : Grant := ⟨c.initial_credits.val, c.unit_bytes.val⟩

def balance (c : CreditEgressState) : Balance := ⟨c.unit_bytes.val, c.available_credits.val⟩

def pool (i : CreditIngressState) : Pool := ⟨i.occupancy_units.val, i.pending_return_units.val⟩

theorem initial_grant (n q : U64) :
    ∃ c, CreditEgressState.new n q = ok c ∧ grant c = ⟨n.val, q.val⟩ ∧
      balance c = ⟨q.val, n.val⟩ ∧
      ∀ trackers, (∀ p ∈ trackers, p = (⟨0, 0⟩ : Pool)) →
        (inventory q.val c.available_credits.val [] trackers []).conserved (grant c) := by
  refine ⟨⟨n, n, q⟩, rfl, rfl, rfl, fun pools h => ?_⟩
  exact (inventory_zero ⟨n.val, q.val⟩ pools h) ▸ initial_conserved _

theorem initial_tracker (l : LinkId) (lane : U32) (q m : U64) :
    ∃ i, CreditIngressState.new l lane q m = ok i ∧
      i.controlled_link = l ∧ i.control_channel_index = lane ∧
      i.unit_bytes = q ∧ i.coalesce_units = m ∧ pool i = ⟨0, 0⟩ := by
  exact ⟨⟨l, lane, q, m, 0#u64, 0#u64⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem units (bytes q : U64) (hq : 0 < q.val) :
    ∃ n, (if bytes = 0#u64 then ok 0#u64 else core.num.U64.div_ceil bytes q) = ok n ∧
      n.val = cost q.val bytes.val := by
  by_cases h : bytes = 0#u64
  · subst bytes
    exact ⟨0#u64, by simp, by simp [cost, DaysExecutor.ceilDiv]⟩
  obtain ⟨n, run, value⟩ := Protocols.success (core.num.U64.div_ceil.spec bytes q (by omega))
  refine ⟨n, by rw [ite_eq_right h]; exact run, Nat.le_antisymm ?_ ?_⟩
  · rw [value, ceilDiv_le_iff_le_mul hq, Nat.mul_comm]
    exact (cost_le hq _ _).mp le_rfl
  · rw [cost_le hq, Nat.mul_comm, value]
    exact (ceilDiv_le_iff_le_mul hq).mp le_rfl

theorem egress_units (c : CreditEgressState) (bytes : U64) (hq : 0 < c.unit_bytes.val) :
    ∃ n, c.packet_units bytes = ok n ∧ n.val = cost c.unit_bytes.val bytes.val :=
  units bytes c.unit_bytes hq

/-- The same, read off a successful call. -/
theorem egress_cost {c : CreditEgressState} {bytes n : U64} (run : c.packet_units bytes = ok n) :
    n.val = cost c.unit_bytes.val bytes.val := by
  rcases Nat.eq_zero_or_pos c.unit_bytes.val with zero | unit
  · have empty : bytes = 0#u64 := by
      by_contra some'
      have divisor : c.unit_bytes = 0#u64 := UScalar.eq_of_val_eq (by simpa using zero)
      simp [CreditEgressState.packet_units, some', divisor, core.num.U64.div_ceil, UScalar.div_ceil] at run
    simp only [CreditEgressState.packet_units, empty, ↓reduceIte, ok.injEq] at run
    simp [← run, cost, DaysExecutor.ceilDiv, empty]
  · obtain ⟨m, again, value⟩ := egress_units c bytes unit
    obtain rfl : n = m := by rw [run] at again; simpa using again
    exact value

theorem ingress_units (i : CreditIngressState) (bytes : U64) (hq : 0 < i.unit_bytes.val) :
    ∃ n, i.packet_units bytes = ok n ∧ n.val = cost i.unit_bytes.val bytes.val :=
  units bytes i.unit_bytes hq

theorem same_units (c : CreditEgressState) (i : CreditIngressState) (bytes : U64)
    (hq : 0 < c.unit_bytes.val) (agrees : i.unit_bytes = c.unit_bytes) :
    ∃ n, c.packet_units bytes = ok n ∧ i.packet_units bytes = ok n ∧
      (n ≤ c.available_credits ↔ fits c.unit_bytes.val c.available_credits.val bytes.val) := by
  obtain ⟨n, run, val⟩ := egress_units c bytes hq
  refine ⟨n, run, ?_, ?_⟩
  · simpa only [CreditIngressState.packet_units, CreditEgressState.packet_units, agrees] using run
  · rw [UScalar.le_equiv, val, cost_le hq, fits]

theorem valid_egress (c : CreditEgressState) :
    validate.credit.valid c = ok (decide (0 < c.initial_credits.val ∧ 0 < c.unit_bytes.val ∧
      c.available_credits.val ≤ c.initial_credits.val)) := by
  simp only [validate.credit.valid, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv,
    show (0#u64).val = 0 from rfl]
  split_ifs <;> simp_all

theorem largest_frame (c : CreditEgressState) (hq : 0 < c.unit_bytes.val) (max : U64) :
    ∃ result, validate.credit.shortfall c max = ok result ∧
      (result = none ↔ covers (grant c) max.val) ∧
      (∀ n ∈ result, n.val = cost c.unit_bytes.val max.val ∧ c.initial_credits.val < n.val) := by
  obtain ⟨n, run, val⟩ := egress_units c max hq
  have le := cost_le hq max.val c.initial_credits.val
  rw [← val] at le
  simp only [validate.credit.shortfall, run, bind_ok, UScalar.lt_equiv, covers, grant, fits, ← le]
  split <;> simp_all
  omega

end CreditProof
