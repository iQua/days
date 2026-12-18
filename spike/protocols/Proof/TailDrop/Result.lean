import Proof.TailDrop.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay
import LeanGuard.Days.TailDropEventLog

namespace TailDropProof

open Aeneas Aeneas.Std Result RustTailDrop.scalar

/-- The packet-limit branch of TailDropEventLog.checkRows, including the
    earlier error on an unrepresentable waiting-packet count. -/
theorem taildrop_action_refines (cap waiting depth bytes node : U64) :
    taildrop_action cap waiting depth bytes node = ok
      (if 2^64 ≤ waiting.val + 1 then .Err (.CounterOverflow node)
       else if 2^64 ≤ depth.val + bytes.val then .Ok .Drop
       else if cap.val ≠ 0 ∧ cap.val < waiting.val + 1 then .Ok .Drop
       else .Ok .Enqueue) := by
  unfold taildrop_action
  have hc := U64.checked_add_bv_spec waiting 1#u64
  rw [U64.max_eq, show (1#u64).val = 1 from rfl] at hc
  cases counted : U64.checked_add waiting 1#u64 with
  | none =>
    rw [counted] at hc
    rw [ite_eq_left (by omega)]
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [bind_tc_ok]
  | some count =>
    rw [counted] at hc
    rw [ite_eq_right (by omega)]
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    have hd := U64.checked_add_bv_spec depth bytes
    rw [U64.max_eq] at hd
    cases summed : U64.checked_add depth bytes with
    | none =>
      rw [summed] at hd
      rw [ite_eq_left (show 2^64 ≤ depth.val + bytes.val by omega)]
      rfl
    | some total =>
      rw [summed] at hd
      rw [ite_eq_right (show ¬2^64 ≤ depth.val + bytes.val by omega)]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
        ite_false, bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl,
        gt_iff_lt, UScalar.lt_equiv]
      split_ifs <;> first | rfl | omega

open LeanGuard.Shared.Witness LeanGuard.Days LeanGuard.Days.LinkReplay
open private LeanGuard.Days.LinkReplay.admit LeanGuard.Days.LinkReplay.candidate
  LeanGuard.Days.LinkReplay.candidates from LeanGuard.Days.LinkReplay

/-- The replay suffix after a successful admission, including scheduler errors. -/
def replayEnqueue (packets : Packets) (q : Queue) (p : Packet) (line hop time rate : Nat) :
    Except String (Queue × Semantics.Aqm.Action) := do
  match q.scheduler with
  | .sp .. | .wfq .. =>
    let (scheduler, i) ← q.scheduler.enqueue line rate time (LeanGuard.Days.LinkReplay.candidate p)
      (← LeanGuard.Days.LinkReplay.candidates packets q.waiting)
    return ({q with scheduler, waiting := q.waiting.insertIdx i (p.payload, hop)}, .enqueue)
  | _ => return ({q with waiting := q.waiting ++ [(p.payload, hop)]}, .enqueue)

/-- Agreement with the admission branch of link replay after the PFC guard.
    The count must have a representable successor. The earlier theorem covers
    the Rust counter error when this condition fails. -/
theorem link_replay_refines (cap waiting depth bytes node : U64)
    (packets : Packets) (q : Queue) (p : Packet) (seed line id hop time rate : Nat)
    (m : Option Monitor) (gate : m.any (fun x => x.xoff > 0 && x.occupancy + p.bytes > x.capacity) = false)
    (noRamp : q.ramp = none) (size : p.bytes = bytes.val)
    (capacity : q.capacity = cap.val) (length : q.waiting.length = waiting.val)
    (countable : waiting.val < U64.max) :
    let run := taildrop_action cap waiting depth bytes node
    let step := LeanGuard.Days.LinkReplay.admit packets q p seed line id hop time rate depth.val m
    (run = ok (.Ok .Drop) ∧ step = .ok (q, .drop)) ∨
    (run = ok (.Ok .Enqueue) ∧ step = replayEnqueue packets q p line hop time rate) := by
  dsimp only
  rw [taildrop_action_refines]
  rw [U64.max_eq] at countable
  have hcount : ¬2^64 ≤ waiting.val + 1 := by omega
  simp only [LeanGuard.Days.LinkReplay.admit, replayEnqueue, gate, Bool.false_eq_true, ite_false, noRamp]
  simp only [hcount, ite_false, capacity, length, size, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : cap.val > 0 ∧ waiting.val ≥ cap.val ∨ depth.val + bytes.val ≥ 2^64
  · left
    constructor
    · split_ifs <;> first | rfl | omega
    · simp only [ite_eq_left h]
      rfl
  · right
    constructor
    · split_ifs <;> first | rfl | omega
    · simp only [ite_eq_right h]
      rfl

end TailDropProof
