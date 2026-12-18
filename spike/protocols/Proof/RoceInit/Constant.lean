import Proof.RoceInit.Count
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.Sources

open private LeanGuard.Days.Sources.Source LeanGuard.Days.Sources.Sender
  LeanGuard.Days.Sources.Source.start LeanGuard.Days.Sources.Source.step
  LeanGuard.Days.Sources.Sender.active from LeanGuard.Days.Sources

namespace RoceInitProof

open Aeneas Aeneas.Std Result RustRoceInit.scenario.compile

private def durationMode (t : TrafficKey) : Bool :=
  match t.termination with | .Bytes _ => false | .DurationNs _ => true

/-- The constant source recorded by LeanGuard's declarations parser. -/
def constantSource (t : TrafficKey) (node : Nat) : LeanGuard.Days.Sources.Source :=
  LeanGuard.Days.Sources.Source.mk node t.initial_delay_ns.val t.interval_ns.val
    t.packet_size_bytes.val (durationMode t)
    (extentStep t).1.val none

def tickTime (t : TrafficKey) (i : Nat) : Nat :=
  t.initial_delay_ns.val + i * t.interval_ns.val

def scheduled (t : TrafficKey) (i payload : Nat) : LeanGuard.Days.Sources.Sender :=
  LeanGuard.Days.Sources.Sender.mk i (i * t.packet_size_bytes.val) .scheduled (tickTime t i) payload 0

def finished (t : TrafficKey) (n payload : Nat) : LeanGuard.Days.Sources.Sender :=
  if n = 0 then LeanGuard.Days.Sources.Sender.mk 0 0 .finished 0 0 0
  else LeanGuard.Days.Sources.Sender.mk n (n * t.packet_size_bytes.val)
    .finished (tickTime t (n - 1)) payload 0

def stopped (t : TrafficKey) (n payload : Nat) : LeanGuard.Days.Sources.Sender :=
  LeanGuard.Days.Sources.Sender.mk n (n * t.packet_size_bytes.val) .stopped (tickTime t n) payload 0

/-- The compiler's count is the exact finishing index for the reference
    constant source. The final packet is full-sized even when the byte
    limit is not a multiple of the packet size. -/
theorem constant_count_refines (t : TrafficKey) (hk : t.kind = .Constant)
    (h : (extentStep t).1.val ≠ 0 →
      t.packet_size_bytes.val ≠ 0 ∧ (extentStep t).2.val ≠ 0) :
    ∃ n, packet_count t = ok n ∧
      (∀ node payload, LeanGuard.Days.Sources.Source.start (constantSource t node) payload =
        if n.val = 0 then finished t 0 payload else scheduled t 0 payload) ∧
      ∀ node i payload stop next, i < n.val →
        LeanGuard.Days.Sources.Source.step (constantSource t node)
          (scheduled t i payload) stop next =
        if i + 1 = n.val then finished t n.val payload
        else if tickTime t (i + 1) > stop then stopped t (i + 1) payload
        else scheduled t (i + 1) next := by
  have run := packet_count_constant t hk
  have hs : ¬ ((extentStep t).1.val ≠ 0 ∧ (extentStep t).2.val = 0) :=
    fun hn => (h hn.1).2 hn.2
  simp only [hs, ite_false] at run
  obtain ⟨n, hn, vn⟩ := run
  have hz : (extentStep t).1.val = 0 ↔ n.val = 0 := by
    rw [vn]
    by_cases he : (extentStep t).1.val = 0
    · simp [he]
    have hstep := Nat.pos_of_ne_zero (h he).2
    rw [← Nat.le_zero, ← Nat.le_zero, ceilDiv_le_iff_le_mul hstep, Nat.mul_zero]
  refine ⟨n, hn, ?_, ?_⟩
  · intro node payload
    simp [LeanGuard.Days.Sources.Source.start, constantSource, hz, scheduled, finished, tickTime]
  intro node i payload stop next hi
  have he : (extentStep t).1.val ≠ 0 := fun e => by have := hz.mp e; omega
  have hm := Nat.pos_of_ne_zero (h he).1
  have hstep := Nat.pos_of_ne_zero (h he).2
  have hend : (extentStep t).1.val ≤ (extentStep t).2.val * (i + 1) ↔ i + 1 = n.val := by
    rw [← ceilDiv_le_iff_le_mul hstep, ← vn]
    omega
  have endAt : (if (durationMode t)
      then tickTime t i + t.interval_ns.val ≥ t.initial_delay_ns.val + (extentStep t).1.val
      else i * t.packet_size_bytes.val + t.packet_size_bytes.val ≥ (extentStep t).1.val)
      ↔ i + 1 = n.val := by
    rw [← hend, Nat.mul_comm _ (i + 1), Nat.succ_mul]
    cases ht : t.termination <;> simp [durationMode, extentStep, ht, tickTime, Nat.add_assoc]
  have time : tickTime t i + t.interval_ns.val = tickTime t (i + 1) := by
    simp [tickTime, Nat.succ_mul, Nat.add_assoc]
  have emitted : i * t.packet_size_bytes.val + t.packet_size_bytes.val >
      i * t.packet_size_bytes.val := by omega
  simp only [LeanGuard.Days.Sources.Source.step, constantSource, scheduled, emitted, ite_true]
  by_cases hd : durationMode t = true <;>
    simp only [hd, Bool.false_eq_true, ite_false, ite_true] at endAt ⊢ <;>
    simp only [endAt] <;> simp only [time] <;>
    by_cases last : i + 1 = n.val
  all_goals
    first
    | (simp only [← last, finished, Nat.succ_ne_zero, ite_false, ite_true, Nat.add_sub_cancel,
        Nat.succ_mul]; rfl)
    | (simp only [last, ite_false, stopped, Nat.succ_mul]; split <;> rfl)

/-- Iterate the reference dispatch step with payload IDs supplied by the caller. -/
def sourcePrefix (t : TrafficKey) (node stop : Nat) (payload : Nat → Nat) :
    Nat → LeanGuard.Days.Sources.Sender
  | 0 => LeanGuard.Days.Sources.Source.start (constantSource t node) (payload 0)
  | i + 1 =>
    let s := sourcePrefix t node stop payload i
    if LeanGuard.Days.Sources.Sender.active s
    then LeanGuard.Days.Sources.Source.step (constantSource t node) s stop (payload (i + 1))
    else s

/-- When the run includes the final tick, every earlier prefix is scheduled
    and the tick at the compiler's count finishes the source. -/
theorem constant_prefix_refines (t : TrafficKey) (hk : t.kind = .Constant)
    (h : (extentStep t).1.val ≠ 0 →
      t.packet_size_bytes.val ≠ 0 ∧ (extentStep t).2.val ≠ 0) :
    ∃ n, packet_count t = ok n ∧
      ∀ node stop payload, (n.val ≠ 0 → tickTime t (n.val - 1) ≤ stop) →
        (∀ i < n.val, sourcePrefix t node stop payload i = scheduled t i (payload i)) ∧
        sourcePrefix t node stop payload n.val = finished t n.val (payload (n.val - 1)) := by
  obtain ⟨n, hn, start, step⟩ := constant_count_refines t hk h
  refine ⟨n, hn, ?_⟩
  intro node stop payload hstop
  have active (i : Nat) :
      LeanGuard.Days.Sources.Sender.active (scheduled t i (payload i)) = true := rfl
  have prefix_ok : ∀ i < n.val,
      sourcePrefix t node stop payload i = scheduled t i (payload i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [sourcePrefix, start, ite_eq_right (Nat.ne_of_gt hi)]
    | succ i ih =>
      intro hi
      have before : tickTime t (i + 1) ≤ stop := by
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
          (hstop (by omega))
      simp only [sourcePrefix, ih (by omega), active, ite_true,
        step node i (payload i) stop (payload (i + 1)) (by omega),
        Nat.ne_of_lt hi, Nat.not_lt_of_le before, ite_false]
  refine ⟨prefix_ok, ?_⟩
  by_cases hz : n.val = 0
  · rw [hz, sourcePrefix, start, ite_eq_left hz]
  · have last : n.val - 1 < n.val := by omega
    have add : n.val - 1 + 1 = n.val := by omega
    conv => lhs; arg 5; rw [← add]
    simp only [sourcePrefix, prefix_ok _ last, active, ite_true, step _ _ _ _ _ last, add]

end RoceInitProof
