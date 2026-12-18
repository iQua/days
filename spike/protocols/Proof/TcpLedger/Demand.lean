import Proof.TcpLedger.Sender
import Proof.Time.Path

namespace TcpSendProof

open Aeneas.Std Result RustTcp.tcp
open LeanGuard.Days.TcpEventLog

theorem amount_le (r : Request) (next flight : Nat) :
    amount r next flight ≤ r.total.val - next ∧
    amount r next flight ≤ (TcpProof.view r.control).cwndBytes - flight := by
  unfold amount
  dsimp only
  split <;> omega

def continueFill (r : Request) : Bool :=
  decide ((TcpProof.view r.control).phase ≠ .fastRecovery)

/-- Natural-number demand (fresh packet count and total fresh bytes).
    The recursion decreases remaining bytes at every admitted segment. -/
def demand (r : Request) (next flight : Nat) (fill : Bool) : Nat × Nat :=
  let n := amount r next flight
  if fill = true ∧ 0 < n then
    let rest := demand r (next + n) (flight + n) (continueFill r)
    (rest.1 + 1, rest.2 + n)
  else (0, 0)
termination_by r.total.val - next
decreasing_by
  have := (amount_le r next flight).1
  omega

def NeedIds (r : Request) (base len : Nat) : Prop :=
  base + len ≤ U64.max ∧ ∀ i < len, r.node.val + r.count.val * (base + i) ≤ U64.max

/-- In particular a fitting final payload is sufficient for every
    preceding ID, even with a full-width source or zero stride. -/
theorem need_ids_iff (r : Request) (base len : Nat) :
    NeedIds r base len ↔ base + len ≤ U64.max ∧
      (0 < len → r.node.val + r.count.val * (base + len - 1) ≤ U64.max) := by
  constructor
  · rintro ⟨room, ids⟩
    refine ⟨room, fun pos => ?_⟩
    rw [show base + len - 1 = base + (len - 1) by omega]
    exact ids _ (by omega)
  · rintro ⟨room, last⟩
    refine ⟨room, fun i small => ?_⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show base + i ≤ base + len - 1 by omega))
      r.node.val).trans (last (by omega))

theorem need_ids_cons (r : Request) (base len : Nat) :
    NeedIds r base (len + 1) ↔ base < U64.max ∧
      r.node.val + r.count.val * base ≤ U64.max ∧ NeedIds r (base + 1) len := by
  constructor
  · rintro ⟨bound, range⟩
    refine ⟨by omega, by simpa using range 0 (by omega), by omega, fun i small => ?_⟩
    rw [show base + 1 + i = base + (i + 1) by omega]
    exact range _ (by omega)
  · rintro ⟨_, current, room, next⟩
    refine ⟨by omega, fun i small => ?_⟩
    cases i with
    | zero => simpa using current
    | succ i =>
      rw [show base + i.succ = base + 1 + i by omega]
      exact next i (by omega)

/-- Exact resources for the loop, without assuming that counters and
    sequence mirrors agree. Neither timestamps nor timer fields enter it. -/
def Capacity (r : Request) (x : SenderWords) (retry : Option U64) (fill : Bool) : Prop :=
  let k := demand r x.next.val x.flight.val fill
  NeedIds r x.cursor.val (k.1 + retry.toList.length) ∧
    x.packets.val + k.1 ≤ U64.max ∧ x.bytes.val + k.2 ≤ U64.max ∧
    x.next.val + k.2 ≤ U64.max ∧ x.flight.val + k.2 ≤ U64.max

theorem acquire_exists (r : Request) (x : SenderWords)
    (cursor : x.cursor.val < U64.max)
    (bound : r.node.val + r.count.val * x.cursor.val ≤ U64.max) :
    ∃ id c, Acquire r x id c := by
  obtain ⟨id, value⟩ := TimeProof.word bound
  obtain ⟨c, count⟩ := TimeProof.word (n := x.cursor.val + 1) cursor
  exact ⟨id, c, (acquire_iff _ _ _ _).mpr ⟨value, count⟩⟩

theorem offer_iff (r : Request) (x : SenderWords) (n : U64)
    (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val) :
    offer r x = ok (some n) ↔ n.val = budget r x ∧ 0 < n.val := by
  have spec := offer_refines r x internal mtu
  split at spec
  · rw [spec]
    exact iff_of_false (by simp) (by omega)
  · obtain ⟨w, call, eq⟩ := spec
    rw [call, Result.ok.injEq, Option.some.injEq, UScalar.eq_equiv]
    omega

theorem stop_iff (r : Request) (x : SenderWords)
    (internal : 0 < TcpProof.mss r.control) (mtu : 0 < r.mss.val) :
    offer r x = ok none ↔ budget r x = 0 := by
  have spec := offer_refines r x internal mtu
  split at spec
  · exact iff_of_true spec (by assumption)
  · obtain ⟨w, call, _⟩ := spec
    exact iff_of_false (by rw [call]; simp) (by assumption)

theorem phase_iff (r : Request) (phase : TcpPhase)
    (internal : 0 < TcpProof.mss r.control) (read : r.control.phase = ok phase) :
    decide (TcpProof.phase phase ≠ .fastRecovery) = continueFill r := by
  obtain ⟨⟨p, getPhase, role⟩, _⟩ := TcpProof.getters_refine r.control r.mss internal
  rw [read, Result.ok.injEq] at getPhase
  subst p
  simp only [role, continueFill]

end TcpSendProof
